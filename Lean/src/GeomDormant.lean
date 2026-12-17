import GeomDeviceSet

/- The prelude is flat. Once a path has reached it, subsequent
   covariance updates only need the score of the transmitted input.
   The strict difference of layer times pays the rank allowance. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor ProbeCalculus Profile WindowPrice WindowPrice.Mux Filter Finset Cascade Prelude
open scoped Classical
variable {K X D I : Type} [Field K] [Fintype D] [DecidableEq D] {A : Env X}
    (c : I ↪ D) (P : Mux K A Unit D 1) (g : Factor)
    {n q : ℕ} {T u B r₀ M : ℝ}
    {γ : Selected c n → Fin (n+1+1) → ℝ}
    (b : ∀ p, Bounds (P.grid g n) p.val (γ p) u B r₀)
    (ht : ∀ p : Selected c n, Late (P.grid g n) p.val u B T)
    (i : Selected c n) (k : Live c n q) (hi : q < beginAt c i)

theorem prelude_bound {r : ℝ} :
    (profile c P g b ht i).G 0 r ≤ Prelude.top (P.grid g n) T i.val 1 - B/16 := by
  let a := (b i).fit (ht i)
  have h₀ := a.reserve_nonneg (show 0 < n+1+2 by omega)
  have he : r ∉ a.strip.band 0 := by rw [a.strip.no_prelude rfl]; simp
  change a.strip.G 0 r ≤ _
  rw [Strip.G,rise_of_notMem _ _ he]
  apply max_le _ h₀
  unfold Strip.P raised
  split
  · exact (add_le_add le_rfl (div_le_div_of_nonneg_left
      (a.strip.nonneg 1 (by omega)) a.strip.pos ‹_›)).trans (a.headroom 0 (by omega))
  exact h₀

include hi in
theorem first_gap (hT : 0 < T) :
    Prelude.top (P.grid g n) T i.val 1 + T ≤
      Prelude.top (P.grid g n) T k.val.1.val (k.val.2.val+1) := by
  let j : Live c n (beginAt c i) := ⟨(i,0),Nat.add_zero _⟩
  have he := pre c P g j T
  change Prelude.top (P.grid g n) T i.val 1 = _ at he
  rw [he,pre c P g k,timeOffset,timeOffset]
  have hh : (q:ℝ) + 1 ≤ (beginAt c i:ℝ) := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right hh hT.le]

include hi in
theorem early_tap {r : ℝ} :
    (profile c P g b ht i).G 0 r ≤ reserve c P g k T B := by
  have hp := (ht i).late
  have hT : 0 < T := by linarith only [hp,start_pos (P.grid g n) i.val]
  apply (prelude_bound c P g b ht i).trans
  unfold reserve
  linarith only [first_gap c P g i k hi hT,hT]

include hi in
set_option maxHeartbeats 750000 in
theorem early_shift (hm : M ≤ B/2*r₀) {s : ℝ}
    (hs : Cascade.D (profile c P g b ht k.val.1).column (k.val.2.val+1) - M ≤ s)
    {r : ℝ} (hr : 0 < r) :
    (profile c P g b ht i).G 0 r - s/r ≤
      (profile c P g b ht k.val.1).column.F (k.val.2.val+1) r := by
  let a := (b k.val.1).fit (ht k.val.1)
  let j := k.val.2.val
  have hj : j+1 < n+1+2 := Nat.succ_lt_succ k.val.2.isLt
  have hd := a.net_score hj hm
  have h₀ := (mul_pos a.budget (a.positive.trans_le (a.lower _))).le.trans (hd.trans hs)
  change _ ≤ max 0 (a.strip.P (j+1) r - Cascade.D a.strip.column (j+1)/r)
  by_cases he : r₀ ≤ r
  · apply le_max_of_le_right
    have hT : 3*B ≤ T := by
      have h := a.far (j+1) hj
      rw [step_succ] at h
      have hp : 0 < T := by linarith only [a.late,start_pos (P.grid g n) k.val.1.val]
      exact h.trans (mul_le_of_le_one_right hp.le a.narrow)
    have hp : 0 < T := by linarith only [hT,a.budget]
    have hg := first_gap c P g i k hi hp
    have hf : Prelude.top (P.grid g n) T k.val.1.val (j+1)-B/8 ≤ a.strip.P (j+1) r :=
      (a.strip.bounds (j+1) hj.le he).1
    have hn : Cascade.D a.strip.column (j+1)/r - s/r ≤ B/2 := by
      rw [← sub_div,div_le_iff₀ hr]
      exact (sub_le_comm.mp hs).trans (hm.trans (mul_le_mul_of_nonneg_left he
        (by linarith only [a.budget])))
    change _ ≤ Prelude.top (P.grid g n) T k.val.1.val (j+1) at hg
    linarith only [prelude_bound c P g b ht i (r := r),hg,hf,hT,hn,a.budget]
  apply le_max_of_le_left
  rw [Strip.low _ _ (by omega) (show r < r₀ from lt_of_not_ge he)]
  exact sub_nonpos.mpr (div_nonneg h₀ hr.le)

end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.early_shift
#print axioms Erdos137.Relative.Multiplex.Clock.early_tap
