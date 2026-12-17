import ShiftKummer
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

namespace Erdos137.Shift
open MeasureTheory Real Filter Topology Set
noncomputable section

lemma gamma_convex : ConvexOn ℝ (Ioi 0) logGamma := Real.convexOn_log_Gamma

lemma psi_mono : MonotoneOn psi (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|h
  · exact le_rfl
  exact (gamma_convex.le_slope_of_hasDerivAt hx hy h (logGamma_deriv hx)).trans
    (gamma_convex.slope_le_of_hasDerivAt hx hy h (logGamma_deriv hy))

lemma psi_bracket {x : ℝ} (hx : 0 < x) : psi x ≤ log x ∧ log x ≤ psi (x+1) := by
  have hs : slope logGamma x (x+1) = log x := by
    rw [slope_def_field,logGamma_shift hx]
    ring
  rw [← hs]
  exact ⟨gamma_convex.le_slope_of_hasDerivAt hx (by exact add_pos hx one_pos)
    (lt_add_one _) (logGamma_deriv hx),gamma_convex.slope_le_of_hasDerivAt hx
    (by exact add_pos hx one_pos) (lt_add_one _) (logGamma_deriv (add_pos hx one_pos))⟩

def H (t : ℝ) := t * log t - t

lemma H_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt H (log x) x := by
  convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')).sub (hasDerivAt_id' x) using 1
  · rfl
  simp [hx.ne']

lemma inc {f f' : ℝ → ℝ} (hf : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hs : ∀ x, 0 < x → 0 ≤ f' x) : MonotoneOn f (Ioi 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hs x (interior_subset hx))

lemma gamma_offset {δ ε : ℝ} (hδ : 0 ≤ δ) (he : δ ≤ ε) :
    MonotoneOn (fun t => logGamma (t+ε) - logGamma (t+δ)) (Ioi 0) := by
  have h (x : ℝ) (hx : 0 < x) {u : ℝ} (hu : 0 ≤ u) :
      HasDerivAt (fun t => logGamma (t+u)) (psi (x+u)) x := by
    simpa [Function.comp_def] using (logGamma_deriv (add_pos_of_pos_of_nonneg hx hu)).comp x
      ((hasDerivAt_id' x).add_const u)
  apply inc (f':=fun t => psi (t+ε)-psi (t+δ))
  · exact fun x hx => (h x hx (hδ.trans he)).sub (h x hx hδ)
  exact fun x hx => sub_nonneg.mpr (psi_mono (add_pos_of_pos_of_nonneg hx hδ)
    (add_pos_of_pos_of_nonneg hx (hδ.trans he)) (by linarith))

theorem gamma_bound {x y δ : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    |(logGamma (y+δ) - logGamma (x+δ)) - (H y - H x)| ≤ log y - log x := by
  have hy := hx.trans_le hxy
  have h1 := gamma_offset (δ:=0) le_rfl hδ hx hy hxy
  simp only [add_zero] at h1
  have h2 := gamma_offset hδ hd hx hy hxy
  have h3 := inc (f:=fun t => H t - logGamma t) (f':=fun t => log t - psi t)
    (fun _ hp => (H_deriv hp).sub (logGamma_deriv hp))
    (fun _ hp => sub_nonneg.mpr (psi_bracket hp).1) hx hy hxy
  have h4 := inc (f:=fun t => logGamma (t+1) - H t) (f':=fun t => psi (t+1) - log t)
    (fun t hp => by
      have hh : HasDerivAt (fun u => logGamma (u+1)) (psi (t+1)) t := by
        simpa [Function.comp_def] using (logGamma_deriv (add_pos hp one_pos)).comp t ((hasDerivAt_id' t).add_const 1)
      exact hh.sub (H_deriv hp))
    (fun _ hp => sub_nonneg.mpr (psi_bracket hp).2) hx hy hxy
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h3,h4,logGamma_shift hx,logGamma_shift hy]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.gamma_bound
