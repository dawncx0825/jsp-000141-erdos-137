import GeomTariffTest

/- The base plan is fixed once for each reading. The auxiliary rows
   and their bands can vary with both accuracies. Only the chosen
   auxiliary tests enter the comparison. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Filter Finset NumberField Real
open scoped Classical BigOperators
attribute [local instance] Reading.finite Reading.nonempty

variable {E : Type} [Field E] [NumberField E]
  (P : WindowPrice.System E) (f : ℕ → ℝ → ℝ) (R : Reading E)

structure Markers where
  G : Plan E R.env
  pure : G.rest.Pure
  admissible : ∀ i, (G.group i).Admissible
  budget : G.budget R.κ f ≤ R.budget

variable {f R}

def Prepared (M : Markers f R)
    (ok : Rows E R.env → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C z D : ℝ, 0 ≤ C ∧
    ∀ ε : ℝ, 0 < ε → ∃ (Y : Rows E R.env) (L B : ℝ) (r : FinPlace E → ℝ),
    let star := M.G.test + Y.test R.κ_pos
    ok Y ∧ Y.Short D ∧
    (∀ i, (Y.D i).lo / (Y.D i).hi = z) ∧ 0 < B ∧ (∀ i, B ≤ (Y.D i).lo) ∧
    (Y.count:ℝ) * Rows.rate z D / B ≤ ε ∧
    1 ≤ L ∧ (R.cold P - P.C.cost star)*L ≤ ε ∧
    P.C.cost (M.G.test + ∑ i, Test.win (Y.W i) ((Y.D i).scale R.κ R.κ_pos)
        (Y.top i - Y.saving i)) ≤ R.disc P + η ∧
    (∀ v ∈ R.S, (P.W v R.κ).cost star ≤ R.warm P v) ∧
    (∀ v, 0 ≤ r v) ∧
    (∀ W : Finset (FinPlace E), ∑ v ∈ W, v.place.weight * r v ≤ C*L) ∧
    (∀ v ∉ R.S, (P.W v R.κ).cost star ≤ r v * R.cold P + (1-r v)*P.C.cost star)

theorem supplies (M : Markers f R) {ok : Rows E R.env → Prop}
    (h : Prepared P M ok)
    (ht : ∀ Y, ok Y → Target P f M.G Y R.κ_pos) : R.Supplies P := by
  intro η hη
  obtain ⟨C,z,D,hC,hrows⟩ := h η hη
  refine ⟨C,hC,?_⟩
  intro ε hε
  obtain ⟨Y,L,B,r,hY,hs,hz,hB,hlo,hsmall,hL,hgap,hd,hw,hr,hcost,hcool⟩ := hrows ε hε
  refine ⟨L,M.G.test + Y.test R.κ_pos,r,hL,hgap,?_,?_,hw,hr,hcost,hcool⟩
  · rw [append_discount M.G M.pure]
    exact hd
  · intro V hV
    exact (ht Y hY V hV).trans (add_le_add le_rfl (add_le_add M.budget
      ((Y.charge R.κ_pos hs hz hB hlo).trans hsmall)))

end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.supplies
