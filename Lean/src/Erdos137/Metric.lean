import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace Erdos137.Beal

/-- Scalar entries of the padded Gram matrix from BEAL.md. The two
nontrivial rows are integral when m and X are integers. -/
theorem paddedGram (m X : ℝ) (hm : m ≠ 0) :
    let a := 4*m*X
    let b := 4*m
    let c := 8*m*X - 5*m^2
    let d := 16*X - 8*m
    let D := (X-m/2)^2/(m/4) + m/4
    let s := (4*m)^2*D + 8*m
    (1+a^2+c^2+7*m^2+2*m^2+(m^2-1) = s*(5*m/4)) ∧
    (a*b+c*d+7*m*2+2*m = s*2) ∧
    (1+b^2+d^2+7*2^2+2+1 = s*(4/m)) ∧
    (5*m/4*(4/m)-2^2 = 1) := by
  dsimp only
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem normalizedHeight (m X : ℝ) (hm : 1 ≤ m) (hx : m+1 ≤ X) :
    (X-m/2)^2/(m/4) + m/4 + 1/(2*m) ≤ X^2/(m/4) := by
  have hp : 0 < m := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hx hp.le]

theorem flagNorm (m i : ℝ) (hm : m ≠ 0) :
    i^2*(4/m) - 4*i + 5*m/4 = m/4 + (i-m/2)^2/(m/4) := by
  field_simp
  ring

end Erdos137.Beal
