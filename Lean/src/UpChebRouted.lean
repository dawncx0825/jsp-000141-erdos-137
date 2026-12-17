import UpTapReadyAt
import UpTapReceive
import UpChebMatched
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Scalar.Frame.Clear
open scoped Classical
noncomputable section
variable {F E I J : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [IsGalois ℚ E] (hF : Module.finrank ℚ F = 2)
  {t : ℝ} (m : Mesh t) (N X : ℕ)
  [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
  (M : I → Coordinates (2*N) J → 𝓞 E) (o : Option J → ℕ)
  (q : Gal(E/ℚ) → ↥m.s → I → ℕ) (z : Fin 2 → 𝓞 E)
  (V : J → Gal(E/ℚ) → ↥m.s → ℕ)

def routed : Prop :=
  ∀ g j, receivesRows M o (q g j) ((baseEquiv hF).symm g).1 z
    (bySlot hF m N X g j) (fun i => V i g j)

theorem flat (hz : (z 0:E) ≠ 0) (hr : routed hF m N X M o q z V) (g : Gal(E/ℚ))
    (hg : ¬ ∃ x : Gal(E/F), x.restrictScalars ℚ = g) (l : ↥m.s)
    (hl : 0 < offset hF m N X E g l) (i : Fin (2*N+1)) :
    admissibleRow M o (q g l) (offset hF m N X E g l) none
      (mainForm J ((1 : Matrix _ _ (𝓞 E)) i)) := by
  refine unmark ((baseEquiv hF).symm g).1 z hz
    (scope M (o ∘ part) (q g l) (offset hF m N X E g l) (o none)) ?_ i
  intro j
  have h₁ := (hr g l).1 j
  rw [bySlot,selected_false hF m N X g hg l j] at h₁
  exact h₁ hl

theorem tilted (hr : routed hF m N X M o q z V)
    (g : Gal(E/F)) (l : ↥m.s) (j : Fin (2*N+1))
    (hj : 0 < indexOrder m (offset hF m N X E) (stair m X) (2*N) g l j) :
    admissibleRow M o (q (g.restrictScalars ℚ) l)
      (indexOrder m (offset hF m N X E) (stair m X) (2*N) g l j) none
      (mainForm J (rho (2*N) (integralMark g z) j)) := by
  have h₁ := (hr (g.restrictScalars ℚ) l).1 j
  have he : (baseEquiv hF).symm (g.restrictScalars ℚ) = (g,true) := by
    rw [← baseEquiv_true hF,Equiv.symm_apply_apply]
  simp only [bySlot,he,selected_true hF m N X g l j] at h₁
  exact h₁ hj

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.flat
#print axioms Erdos137.Taps.Panel.tilted
