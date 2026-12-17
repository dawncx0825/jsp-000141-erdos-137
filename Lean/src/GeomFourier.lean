import TraceCut
import GeomTrace

namespace Erdos137.Trace
open MeasureTheory FourierTransform Complex Set Filter
open scoped Real
noncomputable section

def cutRow (t u : ℝ) := (u:ℂ)^(-vertical t - 1) * traceF u

theorem cut_row_integral {X : ℕ} (hX : 1 ≤ X) (t : ℝ) :
    𝓕 (line (cut X)) t = ∫ u in (1:ℝ)..X, cutRow t u := by
  rw [← mellinLine,mellin]
  have he : (fun u : ℝ => (u:ℂ)^(-vertical t - 1) • cut X u) =ᵐ[volume.restrict (Ioi 0)]
      (Ioc (1:ℝ) X).indicator (cutRow t) := by
    filter_upwards [ae_restrict_of_ae (s:=Ioi (0:ℝ)) (volume.ae_ne (1:ℝ))] with u hu
    by_cases h : 1 < u
    · simp only [cut,cutRow,smul_eq_mul,indicator,mem_Iic,mem_Ioc,h,true_and]
      split <;> simp
    · have hl : u < 1 := lt_of_le_of_ne (not_lt.mp h) hu
      simp [cut,indicator,zeroF hl,h]
  rw [integral_congr_ae he,setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (show Ioc (1:ℝ) X ⊆ Ioi 0 from fun _ hx =>
      zero_lt_one.trans hx.1),intervalIntegral.integral_of_le (by exact_mod_cast hX : (1:ℝ) ≤ X)]

theorem vertical_norm (t : ℝ) : |t| ≤ ‖vertical t‖ := by
  apply le_trans _ (abs_im_le_norm _)
  have he : (vertical t).im = -(2*Real.pi*t) := by simp [vertical]
  rw [he,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  nlinarith [Real.one_le_pi_div_two,abs_nonneg t]

theorem vertical_cpow_norm (t : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖(u:ℂ)^(-vertical t)‖ = 1/Real.sqrt u := by
  have he : (-vertical t).re = -(1/2) := by simp [vertical]
  rw [norm_cpow_eq_rpow_re_of_pos hu,he,Real.rpow_neg hu.le,Real.sqrt_eq_rpow]
  simp only [one_div]

theorem inv_sqrt_step {x : ℝ} (hx : 1 ≤ x) :
    1/Real.sqrt x ≤ 3*(Real.sqrt (x+1)-Real.sqrt x) := by
  have hp : 0 < x := by linarith
  have ha := Real.sq_sqrt hp.le
  have hb := Real.sq_sqrt (show 0 ≤ x+1 by linarith)
  have hc : Real.sqrt (x+1) ≤ 2*Real.sqrt x := by
    nlinarith [Real.sqrt_nonneg x,Real.sqrt_nonneg (x+1)]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc)
    (sub_nonneg.mpr (Real.sqrt_le_sqrt (show x ≤ x+1 by linarith)))]

private theorem unit_estimate {x t : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ |t|) :
    ‖(∫ u in x..(x+1), (u:ℂ)^(-vertical t - 1))‖ ≤
      6*(Real.sqrt (x+1)-Real.sqrt x)/|t| := by
  have hp : 0 < x := by linarith
  have hq : 0 < x+1 := by linarith
  have hn : -vertical t - 1 ≠ -1 := by
    intro h
    have h' := congrArg Complex.re h
    norm_num [vertical] at h'
  rw [integral_cpow (Or.inr ⟨hn,notMem_uIcc_of_lt hp hq⟩),sub_add_cancel,norm_div,norm_neg]
  have hs := norm_sub_le ((↑(x+1):ℂ)^(-vertical t)) ((x:ℂ)^(-vertical t))
  rw [vertical_cpow_norm t hq,vertical_cpow_norm t hp] at hs
  have hm : 1/Real.sqrt (x+1) ≤ 1/Real.sqrt x :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp)
      (Real.sqrt_le_sqrt (show x ≤ x+1 by linarith))
  exact div_le_div₀ (by linarith [inv_sqrt_step hx,one_div_pos.mpr (Real.sqrt_pos.mpr hp)])
    (by linarith [inv_sqrt_step hx]) (by linarith) (vertical_norm t)

private theorem row_step (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 1 ≤ |t|) :
    IntervalIntegrable (cutRow t) volume (k:ℝ) ((k+1:ℕ):ℝ) ∧
      ‖(∫ u in (k:ℝ)..((k+1:ℕ):ℝ), cutRow t u)‖ ≤
        48*(Real.sqrt ((k+1:ℕ):ℝ) - Real.sqrt k)/|t| := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  push_cast
  have he : EqOn (cutRow t) (fun u : ℝ => (u:ℂ)^(-vertical t - 1)*((k%9:ℕ):ℂ))
      (uIoo (k:ℝ) (k+1)) := by
    rw [uIoo_of_le (by linarith)]
    intro u hu
    simp only [cutRow,traceF_eq,Relative.carry_slice k ⟨hu.1.le,hu.2⟩]
  constructor
  · apply (intervalIntegrable_congr_uIoo he).mpr
    exact (intervalIntegral.intervalIntegrable_cpow (Or.inr
      (notMem_uIcc_of_lt (by linarith) (by linarith)))).mul_const _
  · rw [intervalIntegral.integral_congr_uIoo he,intervalIntegral.integral_mul_const,
      norm_mul,norm_natCast]
    have h8 : ((k%9:ℕ):ℝ) ≤ 8 := by exact_mod_cast (by omega : k%9 ≤ 8)
    calc
      _ ≤ (6*(Real.sqrt ((k:ℝ)+1)-Real.sqrt k)/|t|)*8 :=
        mul_le_mul (unit_estimate hk' ht) h8 (Nat.cast_nonneg _)
          ((norm_nonneg _).trans (unit_estimate hk' ht))
      _ = _ := by ring

theorem cut_decay {X : ℕ} (hX : 1 ≤ X) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖𝓕 (line (cut X)) t‖ ≤ 48 * Real.sqrt X / |t| := by
  rw [cut_row_integral hX]
  suffices h : IntervalIntegrable (cutRow t) volume 1 X ∧
      ‖(∫ u in (1:ℝ)..X, cutRow t u)‖ ≤ 48*(Real.sqrt X - 1)/|t| by
    exact h.2.trans (div_le_div_of_nonneg_right (by linarith) (abs_nonneg _))
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    obtain ⟨hi,hs⟩ := row_step k hk ht
    refine ⟨ih.1.trans hi,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hi]
    exact (norm_add_le _ _).trans ((add_le_add ih.2 hs).trans_eq (by ring))

end
end Erdos137.Trace
#print axioms Erdos137.Trace.cut_decay
