import GeomFourier
import GeomKernel

namespace Erdos137.Trace
open MeasureTheory Real FourierTransform Set
open scoped ComplexConjugate
noncomputable section

def halfTail (T : ℝ) : ℝ → ℝ := (Ioi T).indicator (fun t => t ^ (-7/4:ℝ))
def bothTails (T t : ℝ) := halfTail T t + halfTail T (-t)

lemma half_nonneg {T : ℝ} (hT : 0 < T) (t : ℝ) : 0 ≤ halfTail T t := by
  unfold halfTail
  by_cases h : T < t
  · rw [indicator_of_mem (show t ∈ Ioi T from h)]
    exact Real.rpow_nonneg (hT.trans h).le _
  simp [indicator,h]

lemma half_int {T : ℝ} (hT : 0 < T) : Integrable (halfTail T) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-7/4:ℝ) < -1) hT).integrable_indicator
    measurableSet_Ioi

lemma tails_int {T : ℝ} (hT : 0 < T) : Integrable (bothTails T) :=
  (half_int hT).add (half_int hT).comp_neg

lemma tails_mass {T : ℝ} (hT : 0 < T) :
    (∫ t, bothTails T t) = 8/3 * T^(-3/4:ℝ) := by
  unfold bothTails
  rw [integral_add (half_int hT) (half_int hT).comp_neg,integral_neg_eq_self]
  unfold halfTail
  rw [integral_indicator measurableSet_Ioi,integral_Ioi_rpow_of_lt (by norm_num) hT,
    show (-7/4:ℝ)+1= -3/4 by norm_num]
  ring

lemma tails_dom {T t : ℝ} (hT : 0 < T) (ht : T < |t|) :
    |t|^(-7/4:ℝ) ≤ bothTails T t := by
  unfold bothTails
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at ht ⊢
    refine le_add_of_le_of_nonneg ?_ (half_nonneg hT _)
    rw [halfTail,indicator_of_mem (show t ∈ Ioi T from ht)]
  rw [abs_of_nonpos h] at ht ⊢
  refine le_add_of_nonneg_of_le (half_nonneg hT _) ?_
  rw [halfTail,indicator_of_mem (show -t ∈ Ioi T from ht)]

theorem high_bound {T t : ℝ} (hT : 1 ≤ T) (ht : T < |t|) {X : ℕ} (hX : 1 ≤ X) :
    ‖spectralCut X t‖ ≤ 165888 * X * bothTails T t := by
  have ha := hT.trans ht.le
  have hp := zero_lt_one.trans_le ha
  have hk : ‖multiplier t‖ ≤ 72 * |t|^(1/4:ℝ) := kernel_growth ha
  rw [spectralCut,norm_mul,norm_mul,Complex.norm_conj,mul_assoc,← sq]
  refine (mul_le_mul hk (pow_le_pow_left₀ (norm_nonneg _) (cut_decay hX ha) 2)
    (sq_nonneg _) (by positivity)).trans ?_
  refine le_trans (b:=165888 * X * |t|^(-7/4:ℝ)) ?_
    (mul_le_mul_of_nonneg_left (tails_dom (zero_lt_one.trans_le hT) ht) (by positivity))
  rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    show (-7/4:ℝ) = 1/4 - (↑(2:ℕ):ℝ) by norm_num, Real.rpow_sub hp,Real.rpow_natCast]
  exact le_of_eq (by ring)

end
end Erdos137.Trace
#print axioms Erdos137.Trace.high_bound
#print axioms Erdos137.Trace.tails_mass
