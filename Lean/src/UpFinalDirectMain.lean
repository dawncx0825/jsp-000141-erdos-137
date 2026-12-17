import UpFinalBridgeSide
import UpFinalJointSplit
namespace Erdos137.FinalPlanSheet
open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Calibration Erdos137.Calibration.Edge
open Erdos137.FinalPlan Erdos137.FinalStage Erdos137.FinalClose
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical BigOperators Topology
open Erdos137.Calibration.Edge.Joint
open Erdos137.FinalSheetAssembly Erdos137.FinalPlanSetup Erdos137.FinalOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

def liveIndex {J W : Type} [Fintype J] {n : ℕ}
    (l r : Fin (rkCard J n) ≃ (GraphIndex J (Coordinates n J) ⊕ Coordinates n J)) (h : l = r) :
    ((W × J) ⊕ (W × Side J n)) ≃ (W × Fin (rkCard J n)) :=
  Equiv.ofBijective (Sum.elim (fun j => (j.1, l.symm (.inl (.inl j.2))))
    (fun j => (j.1, r.symm (sideCol j.2)))) (by
      subst r
      let C := Coordinates n J
      let u := (Equiv.prodSumDistrib W J (Side J n)).symm.trans
        ((Equiv.refl W).prodCongr ((Equiv.sumAssoc J (C ⊕ C) C).symm.trans l.symm))
      convert u.bijective using 1
      funext x
      rcases x with ⟨w,j⟩ | ⟨w,c|c⟩ <;> rfl)

def mainSeparate {α β γ : Type} (D : γ → Type) (e : α ⊕ β ≃ γ) :
    (∀ i, D i) ≃ (∀ i : α, D (e (.inl i))) × (∀ j : β, D (e (.inr j))) :=
  (Equiv.piCongrLeft D e).symm.trans (Equiv.sumPiEquivProdPi fun s => D (e s))

theorem separate_iso {α β γ : Type} [Finite α] [Finite β] [Finite γ] {D : γ → Type}
    [∀ i, Finite (D i)] (A : ∀ i, Env (D i)) (e : α ⊕ β ≃ γ) :
    (Env.pi A).IsIso ((Env.pi fun i => A (e (.inl i))).prod (Env.pi fun i => A (e (.inr i))))
      (mainSeparate D e) := by
  intro I x y
  constructor
  · exact fun h => ⟨fun i => h (e (.inl i)),fun i => h (e (.inr i))⟩
  · intro h i
    obtain ⟨s,rfl⟩ := e.surjective i
    cases s with
    | inl a => exact h.1 a
    | inr b => exact h.2 b

end
end Erdos137.FinalPlanSheet
