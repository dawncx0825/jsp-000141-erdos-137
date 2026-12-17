import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos137.Beal
open Finset Real Set

/-- Degree thirteen truncation of twice the inverse hyperbolic tangent. -/
def logLo (z : ℚ) : ℚ :=
  2 * (z + z^3/3 + z^5/5 + z^7/7 + z^9/9 + z^11/11 + z^13/13)

/-- Add the geometric majorant beginning at degree fifteen. -/
def logHi (z : ℚ) : ℚ := logLo z + 2*z^15 / (15*(1-z^2))

/-- The derivative of the half-logarithm remainder is y^14/(1-y^2).
On [0,z], replacing its denominator by 1-z^2 gives a polynomial majorant. -/
private theorem logTail15 (z : ℝ) (h₀ : 0 ≤ z) (h₁ : z < 1) :
    1 / 2 * log ((1 + z) / (1 - z)) ≤
      (∑ i ∈ range 7, z ^ (2 * i + 1) / (2 * i + 1)) + z^15 / (15*(1-z^2)) := by
  let F (y : ℝ) := 1 / 2 * log ((1 + y) / (1 - y)) -
    (∑ i ∈ range 7, y ^ (2 * i + 1) / (2 * i + 1)) - y^15 / (15*(1-z^2))
  let G (y : ℝ) := y^14 / (1-y^2) - y^14 / (1-z^2)
  have hden : 0 < 1-z^2 := by nlinarith
  have hder (y : ℝ) (hy : y ∈ Set.Icc 0 z) : HasDerivAt F (G y) y := by
    have h := Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range
      7 (show -1 < y by linarith [hy.1]) (hy.2.trans_lt h₁)
    have ht := (hasDerivAt_pow 15 y).div_const (15*(1-z^2))
    apply (h.sub ht).congr_deriv
    dsimp only [G]
    norm_num [← pow_mul, mul_div_mul_left _ _ (show (15 : ℝ) ≠ 0 by norm_num)]
  have hanti : AntitoneOn F (Set.Icc 0 z) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 z)
      (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hder y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hmem : y ∈ Set.Icc 0 z := interior_subset hy
    have hsq := pow_le_pow_left₀ hmem.1 hmem.2 2
    exact sub_nonpos.mpr (div_le_div_of_nonneg_left (by positivity) hden
      (sub_le_sub_left hsq 1))
  have h := hanti (show (0 : ℝ) ∈ Set.Icc 0 z from ⟨le_rfl,h₀⟩)
    (show z ∈ Set.Icc 0 z from ⟨h₀,le_rfl⟩) h₀
  have hz : F 0 = 0 := by simp [F]
  rw [hz] at h
  dsimp only [F] at h
  linarith

/-- Rational lower and upper bounds in terms of the reduced argument z. -/
theorem logCertRat (z : ℚ) (h₀ : 0 ≤ z) (h₁ : z ≤ 1/3) :
    (logLo z : ℝ) ≤ log ((1+(z:ℝ))/(1-(z:ℝ))) ∧
    log ((1+(z:ℝ))/(1-(z:ℝ))) ≤ (logHi z : ℝ) := by
  have h₀' : (0 : ℝ) ≤ z := by exact_mod_cast h₀
  have h₁' : (z:ℝ) < 1 := by exact_mod_cast (show z < 1 by linarith)
  have hl := Real.sum_range_le_log_div h₀' h₁' 7
  have hu := logTail15 z h₀' h₁'
  have hs : (logLo z : ℝ) =
      2 * (∑ i ∈ range 7, (z:ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
    norm_num [logLo, sum_range_succ]
  have ht : (logHi z : ℝ) = (logLo z : ℝ) + 2 * ((z:ℝ)^15 / (15*(1-(z:ℝ)^2))) := by
    unfold logHi
    push_cast
    ring
  constructor <;> linarith only [hl, hu, hs, ht]

/-- Direct enclosure for a rational argument between one and two. -/
theorem logCert (x : ℚ) (h₀ : 1 ≤ x) (h₁ : x ≤ 2) :
    (logLo ((x-1)/(x+1)) : ℝ) ≤ log (x:ℝ) ∧
    log (x:ℝ) ≤ (logHi ((x-1)/(x+1)) : ℝ) := by
  have hpos : 0 < x+1 := by linarith
  have h := logCertRat ((x-1)/(x+1)) (div_nonneg (by linarith) hpos.le)
    ((div_le_iff₀ hpos).mpr (by linarith))
  have hid : (1 + (((x-1)/(x+1):ℚ):ℝ)) / (1 - (((x-1)/(x+1):ℚ):ℝ)) = (x:ℝ) := by
    have he : (1 + (x-1)/(x+1)) / (1 - (x-1)/(x+1)) = x := by
      have hn : 1 - (x-1)/(x+1) ≠ 0 := by
        have : (x-1)/(x+1) < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
        linarith
      rw [div_eq_iff hn]
      field_simp
      ring
    exact_mod_cast he
  rwa [hid] at h

end Erdos137.Beal
