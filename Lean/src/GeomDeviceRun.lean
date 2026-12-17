import GeomDeviceRead

/- The only data supplied by a marked arm are its coefficients
   and the polynomial itself. No scaled-model readings are assumed. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter Cascade
open scoped Classical BigOperators Topology
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} {κ C M δ T u ε : ℝ} (hk : 0 < κ) (U : Joint.Common E)
  [Fintype X] [Nonempty X]

def poly (m : Mark G) (B : Clock.Device E (pin G D m) n)
    (p : Clock.Selected (pin G D m) n) (b : ℕ)
    (x : ((G.mux P).grid g n).Assign b) :=
  MvPolynomial.rename (Option.map (port G P g m n b))
    (B.node (G.mux P) g (algebraMap E (AlgebraicClosure E)) x p 0)

def Devices (d : Tuning G P g hk U C n M T u ε) (F : ArrayData G P g hk C n M T u δ) :=
  ∀ v m, ∃ B : Clock.Device E (pin G D m) n,
    B.Valid (G.mux P) g U.P.v₀ (wt G P g m C (rad G P g hk C v n) κ T) M (d v m).order ∧
    ∀ b : ℕ, F.n₀ ≤ b → ∀ p x, F.quotient b v m p x = poly G P g m B p b x

set_option maxHeartbeats 1900000 in
theorem recurrences {d : Tuning G P g hk U C n M T u ε}
    {F : ArrayData G P g hk C n M T u δ}
    (h : Devices G P g hk U d F) : Recurrences G P g hk U d F := by
  have := Cone.costs
  have := bose
  have := profiles
  intro v ho m
  obtain ⟨B,hB,he⟩ := h v m
  let L := U.Z.coldLab U.P.v₀
  let R := Routing.run U (routing G P g n) (F.series.batch.suitable U v) ho
  let H := (setup G P g U (d v m).positive.le m (rad G P g hk C v n) κ C).build (d v m).ready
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
  refine ⟨Z,fun Y hY p j hj => (paid Y hY p j hj).covered,?_,?_⟩
  · intro p
    apply Eventually.of_forall
    intro k
    change Bracket.raw R (Bracket.position _ p.val (n+1+1)) k =
      fun x => L.red k (B.value (G.mux P) g R W p (n+2) k x)
    rw [Clock.Device.at_end,Bracket.position,dite_eq_right (lt_irrefl _)]
    rfl
  intro p
  have hl := U.Z.tendsto_b.eventually (eventually_ge_atTop F.n₀)
  filter_upwards [L.eventually_fst.mpr hl] with k hk'
  funext x
  change F.lift U v m p k x = B.value (G.mux P) g R W p 0 k x
  rw [ArrayData.lift,he _ hk',poly,Arena.eval,MvPolynomial.eval₂Hom_rename]
  rfl

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.recurrences
