import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace Erdos137.Relative
open Real Matrix Filter Topology
noncomputable section

variable {M N : Type} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

/-- Log row covolume for a prescribed ordered prefix, specified by
the column form Q. Differences give quotient log volumes. -/
def prefixLog (R : Matrix N M ℂ) (Q : Matrix M M ℂ) : ℝ :=
  log ‖(R * Q⁻¹ * Rᴴ).det‖ / 2

private theorem det_tendsto (R : Matrix N M ℂ)
    {A : ℕ → Matrix M M ℂ} {Q : Matrix M M ℂ} (hQ : Q.det ≠ 0)
    (h : Tendsto A atTop (𝓝 Q)) :
    Tendsto (fun k => (R*(A k)⁻¹*Rᴴ).det) atTop (𝓝 (R*Q⁻¹*Rᴴ).det) := by
  have hi : ContinuousAt Ring.inverse Q.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hQ
  have hc : Continuous (fun B : Matrix M M ℂ => (R * B * Rᴴ).det) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_det
  exact (hc.tendsto _).comp ((continuousAt_matrix_inv Q hi).tendsto.comp h)

theorem prefix_scale (R : Matrix N M ℂ) (Q : Matrix M M ℂ) (hQ : Q.det ≠ 0)
    (hr : (R*Q⁻¹*Rᴴ).det ≠ 0) (k : ℕ) (hk : 0 < k) :
    prefixLog R (((k:ℂ)^2) • Q) + Fintype.card N * log (k:ℝ) = prefixLog R Q := by
  have hp : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  let _ := invertibleOfNonzero (pow_ne_zero 2 hp)
  rw [prefixLog,prefixLog,Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr hQ),invOf_eq_inv,
    Matrix.mul_smul,Matrix.smul_mul,det_smul,norm_mul,norm_pow,norm_inv,norm_pow,
    Complex.norm_natCast,log_mul (by positivity) (norm_ne_zero_iff.mpr hr),log_pow,
    log_inv,log_pow]
  ring

theorem prefix_limit (R : Matrix N M ℂ)
    {A : ℕ → Matrix M M ℂ} {Q : Matrix M M ℂ}
    (hQ : Q.det ≠ 0) (hr : (R*Q⁻¹*Rᴴ).det ≠ 0)
    (h : ∀ i j, Tendsto (fun k => A k i j) atTop (𝓝 (Q i j))) :
    Tendsto (fun k : ℕ => prefixLog R (((k:ℂ)^2) • A k) + Fintype.card N * log (k:ℝ))
      atTop (𝓝 (prefixLog R Q)) := by
  have ha : Tendsto A atTop (𝓝 Q) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)
  have hD : Tendsto (fun k => (A k).det) atTop (𝓝 Q.det) :=
    (continuous_id.matrix_det.tendsto Q).comp ha
  have ht := det_tendsto R hQ ha
  apply ((ht.norm.log (norm_ne_zero_iff.mpr hr)).div_const 2).congr'
  filter_upwards [hD.eventually_ne hQ,ht.eventually_ne hr,eventually_gt_atTop 0] with k hk hR hp
  exact (prefix_scale R (A k) hk hR k hp).symm

end
end Erdos137.Relative
#print axioms Erdos137.Relative.prefix_limit
