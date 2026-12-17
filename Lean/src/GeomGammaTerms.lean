import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Erdos137.Trace
open Complex Filter Topology
noncomputable section

def gaussLog (n : ℕ) (z : ℂ) :=
  z/((n+1:ℕ):ℂ) - log (z+((n+1:ℕ):ℂ)) + log ((n+1:ℕ):ℂ)

def psiTerm (n : ℕ) (z : ℂ) :=
  ((n+1:ℕ):ℂ)⁻¹ - (z+((n+1:ℕ):ℂ))⁻¹

theorem shift_pos (n : ℕ) {z : ℂ} (hz : -1/2 < z.re) :
    0 < (z + ((n+1:ℕ):ℂ)).re := by
  rw [add_re,natCast_re,Nat.cast_succ]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem gaussLog_deriv (n : ℕ) {z : ℂ} (hz : -1/2 < z.re) :
    HasDerivAt (gaussLog n) (psiTerm n z) z := by
  let k := ((n+1:ℕ):ℂ)
  have he : z+k ∈ slitPlane := Or.inl (shift_pos n hz)
  have h := (((hasDerivAt_id' z).div_const k).sub
    (((hasDerivAt_id' z).add_const k).clog he)).add_const (log k)
  simp only [one_div] at h
  exact h

theorem psi_norm (n : ℕ) {z : ℂ} (hz : -1/2 < z.re) :
    ‖psiTerm n z‖ = ‖z‖ / (((n+1:ℕ):ℝ)*‖z+((n+1:ℕ):ℂ)‖) := by
  have h1 : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : z+((n+1:ℕ):ℂ) ≠ 0 := by
    have h := shift_pos n hz
    intro e
    rw [e,zero_re] at h
    exact lt_irrefl _ h
  rw [psiTerm,show ((n+1:ℕ):ℂ)⁻¹ - (z+((n+1:ℕ):ℂ))⁻¹ =
      z/(((n+1:ℕ):ℂ)*(z+((n+1:ℕ):ℂ))) by field_simp;ring,
    norm_div,norm_mul,norm_natCast]

theorem psi_local_bound (n : ℕ) {z : ℂ} (hz : -1/2 < z.re) {R : ℝ} (hr : ‖z‖ < R) :
    ‖psiTerm n z‖ ≤ 2*R*(1/((n+1:ℕ):ℝ)^2) := by
  have hk : 0 < ((n+1:ℕ):ℝ) := by positivity
  have ht : ((n+1:ℕ):ℝ)/2 ≤ ‖z+((n+1:ℕ):ℂ)‖ := by
    apply le_trans _ (re_le_norm _)
    rw [add_re,natCast_re,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [psi_norm n hz]
  calc
    _ ≤ R / (((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)/2)) := by
      exact div_le_div₀ (by linarith [norm_nonneg z]) hr.le (by positivity)
        (mul_le_mul_of_nonneg_left ht hk.le)
    _ = _ := by ring

theorem gaussLog_series {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n => gaussLog n z) ∧ Summable (fun n => psiTerm n z) ∧
      HasDerivAt (fun s => ∑' n, gaussLog n s) (∑' n, psiTerm n z) z := by
  let R := ‖z‖ + 1
  let S := {w : ℂ | -1/2 < w.re} ∩ Metric.ball 0 R
  have ho : IsOpen S := (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hc : IsPreconnected S :=
    ((convex_halfSpace_re_gt (-1/2)).inter (convex_ball (0:ℂ) R)).isPreconnected
  have hs : z ∈ S := ⟨by change -1/2 < z.re; linarith, by simp [R]⟩
  have hs₀ : (0:ℂ) ∈ S :=
    ⟨by change -1/2 < (0:ℂ).re; norm_num,by simp [R];positivity⟩
  have h₀ : Summable (fun n => gaussLog n 0) := by simp [gaussLog]
  have hb : Summable (fun n : ℕ => 2*R*(1/((n+1:ℕ):ℝ)^2)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left _
  have hd (n : ℕ) (w : ℂ) (hw : w ∈ S) := gaussLog_deriv n (z:=w) hw.1
  have he (n : ℕ) (w : ℂ) (hw : w ∈ S) : ‖psiTerm n w‖ ≤ 2*R*(1/((n+1:ℕ):ℝ)^2) :=
    psi_local_bound n hw.1 (by simpa using hw.2)
  exact ⟨summable_of_summable_hasDerivAt_of_isPreconnected hb ho hc hd he hs₀ h₀ hs,
    .of_norm_bounded hb (fun n => he n z hs),
    hasDerivAt_tsum_of_isPreconnected hb ho hc hd he hs₀ h₀ hs⟩

end
end Erdos137.Trace
#print axioms Erdos137.Trace.gaussLog_series
