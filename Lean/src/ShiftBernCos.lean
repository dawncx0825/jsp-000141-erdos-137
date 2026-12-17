import ShiftBernInt
import Mathlib.NumberTheory.ZetaValues

namespace Erdos137.Shift
open Real
noncomputable section

def bernCos (x : ℝ) (k : ℕ) := (cos (k*(2*π)*x)-1)/(2*π^2*k^2)

theorem bernCos_sum (x : ℝ) : HasSum (bernCos x) (primitiveSaw x) := by
  have h := hasSum_one_div_nat_pow_mul_cos (by decide : 1 ≠ (0:ℕ))
    (show Int.fract x ∈ Set.Icc (0:ℝ) 1 from ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
  have h₀ := hasSum_one_div_nat_pow_mul_cos (by decide : 1 ≠ (0:ℕ))
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  have hg := (h.sub h₀).div_const (2*π^2)
  have hc (k : ℕ) : cos (2*π*k*Int.fract x) = cos (k*(2*π)*x) := by
    rw [show 2*π*k*Int.fract x = k*(2*π)*x - ((k:ℤ)*⌊x⌋:ℤ)*(2*π) by
      unfold Int.fract; push_cast; ring,cos_sub_int_mul_two_pi]
  change HasSum _ (((-1:ℝ)^(1+1)*(2*π)^(2*1)/2/(Nat.factorial (2*1)) *
    bernoulliFun (2*1) (Int.fract x) - (-1:ℝ)^(1+1)*(2*π)^(2*1)/2/(Nat.factorial (2*1)) *
    bernoulliFun (2*1) 0)/(2*π^2)) at hg
  simp only [Nat.mul_one,bernoulliFun_two,hc,mul_zero,cos_zero,mul_one] at hg
  convert hg using 1
  · ext k
    unfold bernCos
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · unfold primitiveSaw
    norm_num [Nat.factorial]
    field_simp
    ring

end
end Erdos137.Shift
#print axioms Erdos137.Shift.bernCos_sum
