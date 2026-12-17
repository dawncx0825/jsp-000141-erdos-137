import Erdos137.Fee
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open Real MeasureTheory
noncomputable section
namespace Erdos137.Beal

/-- A clipped exponential integrates the contributions from one slope. -/
def clip (q x a : ℝ) := ∫ t in (0:ℝ)..-log q, min x (a * exp (-t))

theorem clipInterior {q x a : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hl : q*a ≤ x) (hu : x ≤ a) :
    clip q x a = x * log (a/x) + x - a*q := by
  have hx := lt_of_lt_of_le (mul_pos hq ha) hl
  let y := log (a/x)
  have hy : 0 ≤ y := log_nonneg ((one_le_div hx).mpr hu)
  have hy' : y ≤ -log q := by
    rw [← log_inv]
    exact log_le_log (by positivity) (by rw [← one_div, div_le_div_iff₀ hx hq]; nlinarith)
  have ey : a * exp (-y) = x := by
    rw [exp_neg, show y = log (a/x) from rfl, exp_log (by positivity)]
    field_simp
  let f := fun t : ℝ => min x (a * exp (-t))
  have hc : Continuous f := by unfold f; fun_prop
  have h1 : (∫ t in (0:ℝ)..y, f t) = ∫ _t in (0:ℝ)..y, x := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    exact min_eq_left (ey.symm.le.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht.2)) ha.le))
  have h2 : (∫ t in y..-log q, f t) = ∫ t in y..-log q, a * exp (-t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hy'] at ht
    exact min_eq_right ((mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg ht.1)) ha.le).trans ey.le)
  change (∫ t in (0:ℝ)..-log q, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 y) (hc.intervalIntegrable y (-log q)), h1, h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg, integral_exp, neg_neg, exp_log hq, smul_eq_mul]
  change _ = x*y+x-a*q
  linarith

theorem clipFlat {q x a : ℝ} (hq : 0 < q) (hq' : q < 1) (ha : 0 ≤ a)
    (hl : x ≤ q*a) : clip q x a = -log q * x := by
  have he : clip q x a = ∫ _t in (0:ℝ)..-log q, x := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (neg_nonneg.mpr (log_nonpos hq.le hq'.le))] at ht
    have h : q ≤ exp (-t) := by
      rw [← log_le_iff_le_exp hq]
      linarith [ht.2]
    exact min_eq_left (hl.trans (by nlinarith [mul_le_mul_of_nonneg_left h ha]))
  rw [he, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

end Erdos137.Beal
