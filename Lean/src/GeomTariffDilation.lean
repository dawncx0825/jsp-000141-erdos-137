import GeomTariffCommon
import GeomTariffPF

/- Dilation templates for one selected star. The same finite template
   must work at all positive common scales. The expression under the
   scale mean is evaluated on the actual frozen and thermal labs. -/
noncomputable section
namespace Erdos137.Relative.Joint.Common
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Gauss NumberField Newton Cone Finset
open scoped Classical BigOperators
attribute [local instance] allProfiles
variable {E : Type} [Field E] [NumberField E] {κ : ℝ} (U : Common E)
  {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem actual (T : Test E A) (W : Finset (FinPlace E)) (hk : 0 < κ) :
    (∑ v ∈ W, v.place.weight * (U.P.C.cost T - (U.P.W v κ).cost T)) -
      (U.P.C.cost (T.discount κ) - U.P.C.cost T) =
    factorMean (Pool.gap U.Z U.P.v₀ T W hk) := by
  rw [U.cold,U.warm]
  unfold Pool.gap
  simp [Pool.frame, hk, TestPrice.mean, Mean.sub, Mean.sum, Mean.mul]

def Template (T : Test E A) (W : Finset (FinPlace E)) (hk : 0 < κ) (cost : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (u : J → Factor), ∀ g : Factor,
    (∑ j, (g*u j).val * Pool.gap U.Z U.P.v₀ T W hk (g*u j)) ≤
      (∑ j, (g*u j).val) * cost

theorem window (T : Test E A) (hk : 0 < κ) (cost : ℝ)
    (h : ∀ W : Finset (FinPlace E), T.Covered W →
      ∀ η : ℝ, 0 < η → U.Template T W hk (cost + η)) : WindowPF U.P κ T cost := by
  intro W hW
  rw [← sub_le_iff_le_add',U.actual T W hk]
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨J,_,_,u,hu⟩ := h W hW η hη
  exact factorMean_le (Pool.gap_bdd U.Z U.P.v₀ T W hk) u hu

end Erdos137.Relative.Joint.Common
#print axioms Erdos137.Relative.Joint.Common.actual
#print axioms Erdos137.Relative.Joint.Common.window
