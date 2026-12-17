import Erdos137.LogCert
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds

namespace Erdos137.Beal
open Real Filter
open scoped Topology

/-- The trapezoidal bound on one unit interval, from the half-logarithm
remainder estimate at order zero. -/
private theorem logUnitStep (x : ℝ) (hx : 0 < x) :
    log (x+1) - log x ≤ (1/2)/x + (1/2)/(x+1) := by
  let z := 1 / (2*x+1)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z < 1 := by
    unfold z
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have ha : (1+z)/(1-z) = (x+1)/x := by
    rw [div_eq_iff (by linarith : 1-z ≠ 0)]
    unfold z
    field_simp
    ring
  have hb : z/(1-z^2) = ((1/2)/x + (1/2)/(x+1))/2 := by
    rw [div_eq_iff (by nlinarith : 1-z^2 ≠ 0)]
    unfold z
    field_simp
    ring
  have h := Real.log_div_le_sum_range_add hz.le hz' 0
  rw [ha, log_div (by positivity) hx.ne', Finset.sum_range_zero, zero_add,
    show (2*0+1 : ℕ) = 1 by rfl, pow_one, hb] at h
  linarith

private theorem gammaTrapezoid (n : ℕ) (hn : 0 < n) :
    (harmonic n:ℝ) - log n - (1/2)/(n:ℝ) ≤ eulerMascheroniConstant := by
  let f (k : ℕ) := (harmonic k:ℝ) - log k - (1/2)/(k:ℝ)
  have hstep (k : ℕ) (hk : 0 < k) : f k ≤ f (k+1) := by
    have h := logUnitStep k (by exact_mod_cast hk)
    unfold f
    rw [harmonic_succ]
    push_cast
    simp only [div_eq_mul_inv] at h ⊢
    linarith
  have hc : Tendsto (fun k : ℕ => (1/2:ℝ)/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto f atTop (𝓝 eulerMascheroniConstant) := by
    simpa only [sub_zero] using tendsto_harmonic_sub_log.sub hc
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n] with k hk
  change f n ≤ f k
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (hstep k (hn.trans_le hk))

private theorem gamma32 : 0.57713 ≤ eulerMascheroniConstant := by
  have h := gammaTrapezoid 32 (by decide)
  have hh : harmonic 32 = 586061125622639 / 144403552893600 := by norm_num
  rw [hh] at h
  norm_num at h
  have h32 : log 32 = 5 * log 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num, log_pow, Nat.cast_ofNat]
  linarith [log_two_lt_d9]

private theorem logTwoPi : 1.83787 ≤ log (2 * π) := by
  have h := (logCert (1570796/1000000) (by norm_num) (by norm_num)).1
  norm_num [logLo] at h
  have hu := log_le_log (show (0:ℝ) < 2^2 * (392699/250000) by norm_num)
    (show (2:ℝ)^2 * (392699/250000) ≤ 2 * π by linarith [pi_gt_d6])
  rw [log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at hu
  linarith [log_two_gt_d9]

/-- The combined archimedean constant used in the finite-length comparison. -/
theorem smallGamma : 2.415 ≤ eulerMascheroniConstant + log (2 * π) := by
  linarith [gamma32, logTwoPi]

end Erdos137.Beal
