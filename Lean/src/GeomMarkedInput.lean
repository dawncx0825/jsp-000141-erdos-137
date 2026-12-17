import GeomArrayBridge

/- The remaining marked experiment. Only the live local transitions
   and their common array are required. The first variable, charge
   and terminal budgets are supplied by the reduction. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter Cascade
open scoped Classical BigOperators Topology

variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} {κ C M δ T u ε : ℝ} (hk : 0 < κ) (U : Joint.Common E)
  [Fintype X] [Nonempty X]

def Transitions (d : Tuning G P g hk U C n M T u ε) (F : ArrayData G P g hk C n M T u δ) :=
  ∀ v (ho : (Routing.schedule U ((G.mux P).grid g n) κ (rad G P g hk C v n)).OK T)
    (m : Mark G),
    let L := U.Z.coldLab U.P.v₀
    let R := Routing.run U (routing G P g n) (F.series.batch.suitable U v) ho
    let H := (setup G P g U (d v m).positive.le m (rad G P g hk C v n) κ C).build (d v m).ready
    ∃ x : Clock.Selected (pin G D m) n → ℕ → signal L R.Data,
      (∀ V, H.Reads R V → ∀ q < Clock.last (D ⊕ G.Col) n + 2,
        Nonempty (Async.Step (Clock.beginAt (pin G D m)) V (.full (sector G m)) H.col x q)) ∧
      (∀ p, ∀ᶠ k in L.U, H.localSignal R p (n+2) k = x p (n+2) k) ∧
      (∀ p, ∀ᶠ k in L.U, (R.env k).Typed (sector G m) (F.lift U v m p k) ∧
        ∀ r, F.lift U v m p k r ∈ (L.lab k.1).S k.2 ∧
          L.red k (F.lift U v m p k r) = x p 0 k r)

set_option maxHeartbeats 900000 in
theorem lifted {d : Tuning G P g hk U C n M T u ε} {F : ArrayData G P g hk C n M T u δ}
    (h : Transitions G P g hk U d F) : Lifted G P g hk U d F.series := by
  intro v ho m
  obtain ⟨x,hx,ht,hF⟩ := h v ho m
  exact ⟨⟨x,(fun V hV q hq => Classical.choice (hx V hV q hq)),ht,F.lift U v m,
    headVar G P g U m C (rad G P g hk C v n) κ T u M,
    head_size G P g U m C (rad G P g hk C v n) (d v m).positive.le (d v m).ready,
    hF,F.actual U v ho m⟩⟩

def Marked (n : ℕ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ →
  ∀ᶠ C : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
  ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ T in atTop,
    0 < M → 0 < u → (∀ v, Good G P g hk C v n M δ) →
    (∀ v, Prepared G P g hk C v n T u M) →
    ∀ d : Tuning G P g hk U C n M T u ε,
      ∃ F : ArrayData G P g hk C n M T u δ, Transitions G P g hk U d F

theorem construct (h : Marked G P g hk U n) : Construction G P g hk U n := by
  intro ε δ he hd
  filter_upwards [h ε δ he hd] with C hC
  filter_upwards [hC,eventually_gt_atTop 0] with M hM hPos
  filter_upwards [hM] with u hu
  filter_upwards [hu,eventually_all.mpr fun v => prepared G P g hk C v n u hPos.le]
    with T hT hp hu hg d
  obtain ⟨F,hF⟩ := hT hPos hu hg hp d
  exact ⟨F.series,lifted G P g hk U hF⟩

def MarkedInput (U : Joint.Common E) (κ : ℝ) (hk : 0 < κ) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] {A : Env X}
    (G : Joint.Plan E A) {D : Type} [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1),
    ∀ᶠ n in atTop, ∀ g : Factor, Marked G P g hk U n

theorem marked_price [IsTotallyComplex E] (h : MarkedInput U κ hk)
    (hp : G.rest.Pure) (ha : ∀ i, (G.group i).Admissible) :
    ∀ Y : Joint.Rows E A, Joint.Target U.P Erdos137.Up.loose G Y hk := by
  refine price G hk U ?_ hp ha
  intro Z _ _ B H I _ _ Q
  exact (h H Q).mono (fun _ hn a => construct H Q a hk U (hn a))

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.lifted
#print axioms Erdos137.Relative.Multiplex.Gather.marked_price
