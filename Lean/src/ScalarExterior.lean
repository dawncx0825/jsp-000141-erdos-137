import ScalarDot
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Uniform tail estimate. Use the Haar density du/u in both variables.
All constants multiplying the kernels can be included in C. -/
namespace Erdos137.Scalar.Sink
open MeasureTheory Filter Topology Real Set
noncomputable section

theorem tail_kernel {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (h : 2*u ≤ v) :
    1/(v+u) ≤ 1/|v-u| ∧ 1/|v-u| ≤ 2/v := by
  have he : 0 < v-u := by linarith
  rw [abs_of_pos he]
  constructor
  · exact one_div_le_one_div_of_le he (by linarith)
  · exact (div_le_div_iff₀ he hv).mpr (by linarith)

theorem tail_integral {c : ℝ} (hc : 0 < c) :
    (∫ v : ℝ in Ioi c, 2*v^(-2:ℝ)) = 2/c := by
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hc,
    show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one]
  ring

theorem tail_cost {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (C : ℝ) :
    (∫ u : ℝ in a..b, u⁻¹ * (∫ v : ℝ in Ioi c, C*(2*v^(-2:ℝ)))) =
      2*C*Real.log (b/a)/c := by
  rw [intervalIntegral.integral_mul_const,integral_const_mul,tail_integral hc,
    integral_inv_of_pos ha hb]
  ring

theorem tail_limit (a b C : ℝ) (ha : 0 < a) :
    Tendsto (fun M : ℕ => 2*C*Real.log (b/a)/(((M:ℝ)-1)*a)) atTop (𝓝 0) := by
  have ht : Tendsto (fun M : ℕ => ((M:ℝ)-1)*a) atTop atTop :=
    by simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const ha
  exact tendsto_const_nhds.div_atTop ht

theorem far_enough (a b : ℝ) (ha : 0 < a) :
    ∀ᶠ M : ℕ in atTop, 2*b ≤ ((M:ℝ)-1)*a := by
  have ht : Tendsto (fun M : ℕ => ((M:ℝ)-1)*a) atTop atTop :=
    by simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const ha
  exact ht.eventually (eventually_ge_atTop _)

end
end Erdos137.Scalar.Sink
