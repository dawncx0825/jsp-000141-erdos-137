import GeomTariffGrid

/- Conditional PF for each chosen star in neutral substitution. The
   dilation template depends on the outer accuracy, while b, the log
   radii and the accuracy of the local simulations may vary per scale. -/
noncomputable section
namespace Erdos137.Relative.Joint.Common
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Gauss NumberField Newton Cone Finset
open scoped Classical BigOperators
attribute [local instance] Reading.finite Reading.nonempty

variable {E : Type} [Field E] [NumberField E] {κ : ℝ} (U : Common E)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {f : ℕ → ℝ → ℝ}

def Sheets (f : ℕ → ℝ → ℝ) (G : Plan E A) (Y : Rows E A) (hk : 0 < κ) : Prop :=
  let T := G.test + Y.test hk
  ∀ V : Finset (FinPlace E), T.Covered V → ∀ δ : ℝ, 0 < δ →
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (u : J → Factor),
      ∀ g : Factor, ∀ ε : ℝ, 0 < ε →
        Nonempty (U.Estimate T Y V hk (fun j => g*u j)
          (G.budget κ f + κ * (Y.test hk).fee + δ) ε)

variable [IsTotallyComplex E]
theorem target {G : Plan E A} {Y : Rows E A} {hk : 0 < κ}
    (h : U.Sheets f G Y hk) : Target U.P f G Y hk := by
  apply U.window _ hk
  intro V hv δ hδ
  obtain ⟨J,fJ,nJ,u,hu⟩ := h V hv δ hδ
  refine ⟨J,fJ,nJ,u,?_⟩
  intro g
  apply le_of_forall_pos_le_add
  intro η hη
  have hm : 0 ≤ mass V := sum_nonneg fun v _ => v.place.weight_pos.le
  have hp : 0 < mass V + 2 := by positivity
  obtain ⟨H⟩ := hu g _ (div_pos hη hp)
  have he := H.bound ((Test.all_add ..).mp hv).2
  simpa only [mul_div_cancel₀ _ hp.ne'] using he

theorem supplies {R : Reading E} (M : Markers f R)
    (h : Prepared U.P M (fun Y => U.Sheets f M.G Y R.κ_pos)) : R.Supplies U.P :=
  Joint.supplies U.P M h (fun _ hy => U.target hy)

end Erdos137.Relative.Joint.Common
#print axioms Erdos137.Relative.Joint.Common.target
#print axioms Erdos137.Relative.Joint.Common.supplies
