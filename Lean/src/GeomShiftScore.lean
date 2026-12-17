import GeomRecurrence

/- An additive correction may come from a different slot on this
   same live edge. Reserve B/16 below the common height for all
   letters. The polynomial score pays the residual on the band. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Prelude.Fit
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice Finset Cascade Profile
open scoped Classical
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  {P : Mux K A J D N} {i : D} {γ : Fin (N+1) → ℝ} {T u B r₀ M d : ℝ}
  (a : Fit P i γ T u B r₀) {j : ℕ}

theorem net_score (hj : j < N+2) (hm : M ≤ B/2*r₀) :
    B * a.strip.l j ≤ Cascade.D a.strip.column j - M := by
  have hg : 2*B ≤ gap P T i γ j :=
    (a.wide j hj).trans (mul_le_of_le_one_right (a.sep j hj).le a.narrow)
  have h := mul_le_mul_of_nonneg_right hg (a.positive.le.trans (a.lower j))
  have hl := mul_le_mul_of_nonneg_left (a.lower j) a.budget.le
  change B * freq P T i j ≤ gap P T i γ j * freq P T i j + a.δ j - M
  linarith only [h,hl,hm,(abs_le.mp (a.diff j hj)).1]

include a in
theorem reserve_nonneg (hj : j < N+2) : 0 ≤ top P T i (j+1) - B/16 := by
  linarith only [a.clear j hj,a.budget]

set_option maxHeartbeats 600000 in
theorem correction (hj : j+1 < N+2) (hm : M ≤ B/2*r₀)
    (hd : Cascade.D a.strip.column (j+1) - M ≤ d) {r : ℝ} (hr : 0 < r) :
    a.strip.G j r ≤ top P T i (j+1) - B/16 + d/r := by
  have h := (a.net_score hj hm).trans hd
  have hp : 0 < a.strip.l (j+1) := a.positive.trans_le (a.lower _)
  have hd' := (mul_pos a.budget hp).le.trans h
  have h₀ := a.reserve_nonneg (Nat.lt_of_succ_lt hj)
  by_cases he : r ∈ a.strip.band j
  · have hl : r ≤ a.strip.l (j+1) :=
      (le_mul_of_one_le_right hr.le (le_add_of_nonneg_right a.margin.le)).trans (he.2 hj).le
    have hb := (le_div_iff₀ hr).mpr ((mul_le_mul_of_nonneg_left hl a.budget.le).trans h)
    refine (a.strip.tap_bound _ (Nat.lt_of_succ_lt hj) hr).trans ?_
    change a.h j ≤ _
    linarith only [(abs_le.mp (a.taps j (Nat.lt_of_succ_lt hj))).2,hb,a.budget]
  refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg hd' hr.le))
  rw [Strip.G,rise_of_notMem _ _ he]
  apply max_le _ h₀
  unfold Strip.P raised
  split
  · exact (add_le_add le_rfl (div_le_div_of_nonneg_left
      (a.strip.nonneg _ (Nat.le_of_lt hj)) a.strip.pos ‹_›)).trans
        (a.headroom j (Nat.lt_of_succ_lt hj))
  exact h₀

end Erdos137.Relative.Multiplex.Prelude.Fit
#print axioms Erdos137.Relative.Multiplex.Prelude.Fit.correction
