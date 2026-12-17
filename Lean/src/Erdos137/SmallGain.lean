import Erdos137.Reduction

open Real

namespace Erdos137.Beal

theorem smallGainLow (x R : ℝ) (_hR : 0 < R) (hl : (2/25 : ℝ)/2 ≤ x)
    (hu : x ≤ 1/2) (hb : x ≤ 3*(2/25 : ℝ)/2) :
    gain (2/25) x - x*(log R/2) =
      x*(1 + log ((1/2)/x) - log R/2) - (2/25)/2 := by
  have hq : (0 : ℝ) < 2/25 := by norm_num
  rw [gain, clipInterior (x := x) (a := 1/2) hq (by norm_num) (by linarith) hu,
    clipFlat (x := x) (a := 3/2) hq (by norm_num) (by norm_num) (by linarith)]
  ring

theorem smallGainHigh (x R : ℝ) (_hR : 0 < R) (hl : (2/25 : ℝ)/2 ≤ x)
    (hu : x ≤ 1/2) (hb : 3*(2/25 : ℝ)/2 ≤ x) :
    gain (2/25) x - x*(log R/2) =
      2*x - 2*(2/25) + x*(log (3*(2/25)/(4*x^2)) - log R/2) := by
  have hq : (0 : ℝ) < 2/25 := by norm_num
  have hx : 0 < x := by linarith
  have he : 3*(2/25 : ℝ)/(4*x^2) = ((1/2)/x)*((3/2)/x)*(2/25) := by
    field_simp
    ring
  rw [gain, clipInterior (x := x) (a := 1/2) hq (by norm_num) (by linarith) hu,
    clipInterior (x := x) (a := 3/2) hq (by norm_num) (by linarith) (by linarith),
    he, log_mul (by positivity) hq.ne', log_mul (by positivity) (by positivity)]
  ring

end Erdos137.Beal
