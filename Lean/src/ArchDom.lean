import ArchResolvent

namespace Erdos137.Trace
open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate
noncomputable section

def part (a b : ℝ) (k : ℕ) (t : ℝ) := psiTerm k (vertical t/2) / 2 * pair a b 0 t

lemma part_eq (a b : ℝ) (k : ℕ) (t : ℝ) : part a b k t =
    pair a b 0 t / (2*((k:ℝ)+1):ℝ) - resolvent a b (2*((k:ℝ)+1)) t := by
  unfold part psiTerm resolvent
  push_cast
  rw [show vertical t/2 + (k+1:ℂ) = (vertical t + 2*(k+1))/2 by ring, inv_div,div_mul_eq_div_div]
  ring

lemma part_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) : Integrable (part a b k) := by
  unfold part
  exact (((pair_int ha hb le_rfl).div_const ((2*((k:ℝ)+1):ℝ):ℂ)).sub
    (resolvent_int ha hb (z:=2*((k:ℝ)+1)) (by positivity))).congr
    (Eventually.of_forall fun t => (part_eq a b k t).symm)

lemma psi_ball {T t : ℝ} (hT : 1 ≤ T) (ht : |t| ≤ T) :
    (∑' k, ‖psiTerm k (vertical t/2)‖) ≤ 48*T^(1/4:ℝ) := by
  have hp := zero_lt_one.trans_le hT
  refine (psi_sum_bound (show 0 < (vertical t/2).re by rw [vertical_half_re]; norm_num)).trans ?_
  have h := Real.log_le_log (by positivity : 0 < 1+‖vertical t/2‖)
    (show 1+‖vertical t/2‖ ≤ 6*T by linarith [vertical_half_bound t])
  rw [Real.log_mul (by norm_num) hp.ne'] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (6:ℝ)),
    Real.log_le_rpow_div hp.le (by norm_num : 0 < (1/4:ℝ)),
    Real.one_le_rpow hT (by norm_num : 0 ≤ (1/4:ℝ))]

lemma part_sum (a b t : ℝ) : Summable (fun k => part a b k t) :=
  ((gaussLog_series (show 0 < (vertical t/2).re by rw [vertical_half_re]; norm_num)).2.1.div_const
    2).mul_right _

lemma part_norm (a b t : ℝ) :
    (∑' k, ‖part a b k t‖) = (∑' k, ‖psiTerm k (vertical t/2)‖) / 2 * ‖pair a b 0 t‖ := by
  simp only [part,norm_mul,norm_div,Complex.norm_ofNat,tsum_mul_right,tsum_div_const]

lemma wave_bound {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ≠ 0) :
    ‖wave a 0 t‖ ≤ √a / |t| := by
  rw [wave,norm_div,Complex.ofReal_zero,add_zero,Complex.norm_cpow_eq_rpow_re_of_pos ha,
    show (vertical t).re = 1/2 by simp [vertical],← Real.sqrt_eq_rpow]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (abs_pos.mpr ht) (vertical_norm _)

lemma part_dom {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (∑' k, ‖part a b k t‖) ≤ 24 * ‖pair a b 0 t‖ +
      (24*√a*√b) * bothTails 1 t := by
  rw [part_norm]
  rcases le_or_gt |t| 1 with h|h
  · have he := psi_ball le_rfl h
    rw [Real.one_rpow] at he
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      (mul_nonneg (by positivity) (add_nonneg (half_nonneg one_pos _) (half_nonneg one_pos _)))
  have hp := zero_lt_one.trans h
  have ht := abs_pos.mp hp
  apply le_add_of_nonneg_of_le (by positivity)
  rw [pair,norm_mul,Complex.norm_conj]
  refine (mul_le_mul (div_le_div_of_nonneg_right (psi_ball h.le le_rfl) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul (wave_bound ha ht) (wave_bound hb ht) (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tails_dom one_pos h) (by positivity))
  rw [show (-7/4:ℝ) = 1/4 - (↑(2:ℕ):ℝ) by norm_num, Real.rpow_sub hp,Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem part_norm_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t => ∑' k, ‖part a b k t‖) := by
  refine (((pair_int ha hb le_rfl).norm.const_mul 24).add
    ((tails_int one_pos).const_mul (24*√a*√b))).mono' ?_ ?_
  · exact AEStronglyMeasurable.tsum (fun k => (part_int ha hb k).norm.aestronglyMeasurable)
  filter_upwards with t
  rw [Real.norm_of_nonneg (tsum_nonneg fun k => norm_nonneg _)]
  exact part_dom ha hb t

end
end Erdos137.Trace
#print axioms Erdos137.Trace.part_norm_int
