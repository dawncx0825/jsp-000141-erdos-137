import GeomLiveRun

/- A fixed algebraic recurrence on each group suffices. All scores,
   reductions, radial updates and row comparisons are then forced. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter Cascade
open scoped Classical BigOperators Topology
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} {κ C M δ T u ε : ℝ} (hk : 0 < κ) (U : Joint.Common E)
  [Fintype X] [Nonempty X]

def Recurrences (d : Tuning G P g hk U C n M T u ε) (F : ArrayData G P g hk C n M T u δ) :=
  ∀ v (ho : (Routing.schedule U ((G.mux P).grid g n) κ (rad G P g hk C v n)).OK T)
    (m : Mark G),
    let L := U.Z.coldLab U.P.v₀
    let R := Routing.run U (routing G P g n) (F.series.batch.suitable U v) ho
    let H := (setup G P g U (d v m).positive.le m (rad G P g hk C v n) κ C).build (d v m).ready
    let W := chart G P g U m C (rad G P g hk C v n) κ T u M
    ∃ Z : Async.Recursion R.env (sector G m) W (d v m).order (Clock.last (D ⊕ G.Col) n + 2),
      (∀ V, H.Reads R V → ∀ p j, j < n+2 →
        Bracket.Fund R V (.full (sector G m)) ((H.col p).G j) (Z.addSignal p j)) ∧
      (∀ p, ∀ᶠ k in L.U, H.localSignal R p (n+2) k = Z.reduction p (n+2) k) ∧
      (∀ p, ∀ᶠ k in L.U, F.lift U v m p k = Z.x p 0 k)

set_option maxHeartbeats 1400000 in
theorem transitions_of_recurrence {d : Tuning G P g hk U C n M T u ε}
    {F : ArrayData G P g hk C n M T u δ}
    (h : Recurrences G P g hk U d F) : Transitions G P g hk U d F := by
  intro v ho m
  obtain ⟨Z,hz,hl,h0⟩ := h v ho m
  let H := (setup G P g U (d v m).positive.le m (rad G P g hk C v n) κ C).build (d v m).ready
  have last := Clock.final_time (pin G D m) (n := n)
  refine ⟨Z.reduction,?_,hl,?_⟩
  · intro V hV q hq
    let o := Clock.phase (pin G D m) (G.mux P) g M H.b H.late q
      (d v m).width.le (d v m).reserve
    refine ⟨Z.step (z := H.col) (d v m).positive last
      (fun p j hj => (hz V hV p j hj).read) q hq o ?_ ?_ rfl⟩
    · intro s
      exact (score_eq G P g U m C (rad G P g hk C v n) (d v m).positive.le
        (d v m).ready s.val.1 s.val.2.succ).symm
    exact Clock.phase_eq (pin G D m) (G.mux P) g M H.b H.late
      (d v m).width.le (d v m).reserve (fun _ => rfl)
  intro p
  filter_upwards [h0 p,Z.valid_at (d v m).positive last p 0 (Nat.zero_le _)] with k he hi
  rw [he]
  exact ⟨hi.1,fun r => ⟨hi.2 r,rfl⟩⟩

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.transitions_of_recurrence
