import GeomEchoPacket

noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter Cascade
open scoped Classical BigOperators Topology
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} {κ C M δ T u ε : ℝ} (hk : 0 < κ) (U : Joint.Common E)
  [Fintype X] [Nonempty X]

def extendedPoly (m : Mark G) (B : Clock.Device E (pin G D m) n)
    (Y : Clock.Echo E (pin G D m) n)
    (p : Clock.Selected (pin G D m) n) (b : ℕ)
    (x : ((G.mux P).grid g n).Assign b) :=
  MvPolynomial.rename (Option.map (port G P g m n b))
    (Y.final B (G.mux P) g (algebraMap E (AlgebraicClosure E)) x p)

def ExtendedDevices (d : Tuning G P g hk U C n M T u ε) (F : ArrayData G P g hk C n M T u δ) :=
  ∀ v m, ∃ B : Clock.Device E (pin G D m) n, ∃ Y : Clock.Echo E (pin G D m) n,
    Y.Valid U.P.v₀ (wt G P g m C (rad G P g hk C v n) κ T) M ∧
    B.Valid (G.mux P) g U.P.v₀ (wt G P g m C (rad G P g hk C v n) κ T) M (d v m).order ∧
    ∀ b : ℕ, F.n₀ ≤ b → ∀ p x, F.quotient b v m p x = extendedPoly G P g m B Y p b x

set_option maxHeartbeats 3500000 in
theorem extended_packets {d : Tuning G P g hk U C n M T u ε}
    {F : ArrayData G P g hk C n M T u δ}
    (h : ExtendedDevices G P g hk U d F) : Packets G P g U F.series.batch (fun _ => ε) := by
  have := Cone.costs
  have := bose
  have := profiles
  intro v ho m
  obtain ⟨B,Y,hy,hB,he⟩ := h v m
  let L := U.Z.coldLab U.P.v₀
  let R := Routing.run U (routing G P g n) (F.series.batch.suitable U v) ho
  let S := (setup G P g U (d v m).positive.le m (rad G P g hk C v n) κ C)
  let H := S.build (d v m).ready
  let W := chart G P g U m C (rad G P g hk C v n) κ T u M
  have paid (V) (hV : H.Reads R V) (p) (j) (hj : j < n+2) :
      Bracket.Fed R V (sector G m) ((H.col p).G j) (B.stage (G.mux P) g R W p j) := by
    let t : Clock.Live (pin G D m) n (Clock.beginAt (pin G D m) p + j) :=
      ⟨(p,⟨j,hj⟩),rfl⟩
    rw [Clock.Device.stage,dite_eq_left hj]
    exact B.pulse_fed (G.mux P) g R W H.b H.late t (same_cut G P g m) rfl H.norm
      hV.paid (hV.input p j hj.le) (d v m).reserve hB
      (score_eq G P g U m C (rad G P g hk C v n) (d v m).positive.le
        (d v m).ready p t.val.2.succ).symm
  obtain ⟨V,_,hV⟩ := H.reads R
  let Z : Async.Recursion R.env (sector G m) W (d v m).order
      (Clock.last (D ⊕ G.Col) n + 2) :=
    { x := B.value (G.mux P) g R W
      y := B.stage (G.mux P) g R W
      P := B.wire
      valid := hB.main
      addend := fun p j hj => (paid V hV p j hj).clean
      last := fun p => by rw [Clock.Device.at_end]; exact Bracket.tail_clean R _ (same_cut G P g m p)
      update := fun _ _ => .of_forall fun t => B.update (G.mux P) g R W t }

  have last := Clock.final_time (pin G D m) (n := n)
  refine (H.echo_packet R (d v m).ready.positive.le (d v m).ready.small (d v m).width.le
    (Routing.output U (routing G P g n) (F.series.batch.suitable U v) ho)
    (Clock.beginAt (pin G D m)) Z.reduction last ?_ ?_
    (Y.output B (G.mux P) g R W) (headVar G P g U m C (rad G P g hk C v n) κ T u M)
    (head_size G P g U m C (rad G P g hk C v n) (d v m).positive.le (d v m).ready)
    ?_ ?_).mono (S.budget (d v m).ready)
  · intro V hV q hq
    let o := Clock.phase (pin G D m) (G.mux P) g M H.b H.late q
      (d v m).width.le (d v m).reserve
    refine Z.step (z := H.col) (d v m).positive last
      (fun p j hj => (paid V hV p j hj).covered.read) q hq o ?_ ?_ rfl
    · intro s
      exact (score_eq G P g U m C (rad G P g hk C v n) (d v m).positive.le
        (d v m).ready s.val.1 s.val.2.succ).symm
    exact Clock.phase_eq (pin G D m) (G.mux P) g M H.b H.late
      (d v m).width.le (d v m).reserve (fun _ => rfl)
  · intro p
    apply Eventually.of_forall
    intro k
    change Bracket.raw R (Bracket.position _ p.val (n+1+1)) k =
      fun x => L.red k (B.value (G.mux P) g R W p (n+2) k x)
    rw [Clock.Device.at_end,Bracket.position,dite_eq_right (lt_irrefl _)]
    rfl
  · intro V hV V' hV' i
    refine Y.covered B (G.mux P) g R W H.b H.late (same_cut G P g m) H.norm
      (hV.paid.trans hV'.paid) (d v m).reserve hy
      (fun p j => (score_eq G P g U m C (rad G P g hk C v n) (d v m).positive.le
        (d v m).ready p j.succ).symm) ?_ ?_ i
    · intro p j hj
      have hc := Z.valid_at (d v m).positive last p (j+1) (Nat.succ_le_of_lt hj)
      exact ⟨hc,hc.mono (fun k ht _ _ h => congrArg (L.red k) (ht.1 h)),hV'.F p j hj⟩
    intro p
    have hc := Z.valid_at (d v m).positive last p 0 (Nat.zero_le _)
    exact ⟨hc,hc.mono (fun k ht _ _ h => congrArg (L.red k) (ht.1 h)),hV'.G p 0 (Nat.zero_le _)⟩
  intro p
  have hl := U.Z.tendsto_b.eventually (eventually_ge_atTop F.n₀)
  filter_upwards [L.eventually_fst.mpr hl,F.actual U v ho m p] with k hk' hh
  refine Eq.trans ?_ hh
  funext x
  suffices e : F.lift U v m p k x = Y.output B (G.mux P) g R W p k x by rw [← e]; rfl
  unfold ArrayData.lift
  erw [he _ hk' p x,extendedPoly,Arena.eval,MvPolynomial.eval₂Hom_rename]
  rfl

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.extended_packets
