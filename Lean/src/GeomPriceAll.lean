import GeomLedgerTarget
import GeomReduce
import GeomPacketLayout

/- S §A7. The remaining comparison is needed only for literal ordinary
   columns, with the individual labelled packets attached unchanged. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice Finset Joint Real Filter NumberField
open scoped Classical BigOperators Topology

variable {E X : Type} [Field E] [NumberField E] {A : Env X}
  [Finite X] [Nonempty X] {κ : ℝ} (W : Joint.Common E)

def Attached (hk : 0 < κ) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (G : Plan E A) (Y : Joint.Rows E A), G.rest.Pure →
    (∀ i, (G.group i).Admissible) →
    ∀ {D : Type} [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1),
      Exact P (G.rest + Y.test hk) →
      ∃ b : D ⊕ G.Col → ℝ, ∀ᶠ n in atTop, ∀ g : Factor,
        ∃ H : Ledger E (D ⊕ G.Col) n,
          H.Covered (G.mux P) G Y hk g ∧ H.Supply (G.mux P) W g κ b

theorem all_rows [IsTotallyComplex E] (hk : 0 < κ) (pay : Attached W hk)
    (G : Plan E A) (hp : G.rest.Pure) (ha : ∀ i, (G.group i).Admissible) :
    ∀ Y : Joint.Rows E A, Target W.P Erdos137.Up.loose G Y hk := by
  let := Joint.allProfiles
  intro Y
  refine reduce_target hk ?_ G hp ha Y
  intro Z _ _ B M ht hl hm R
  obtain ⟨D,_,P,hP⟩ := literal _ (Reduction.extra_literal hl R hk)
  exact ledger_target (M.mux P) W ht hm (M.mux_exact hP) (pay M R ht hm P hP)

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.all_rows
