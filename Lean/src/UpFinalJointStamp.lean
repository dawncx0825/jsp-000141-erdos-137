import UpFinalJointCost
set_option autoImplicit false

namespace Erdos137.FinalPlan

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlanBox Erdos137.FinalClose Erdos137.FinalStage
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Erdos137.Relative.Joint.allProfiles
attribute [local instance] Erdos137.Calibration.pageFintype

theorem row_stamp {K I X Γ : Type} [Field K] [NumberField K]
    [Fintype I] [Finite X] [Nonempty X] [Fintype Γ] {n : ℕ} {A : Env X}
    (e : Fin n ≃ Γ) (c : I → Cut) (f : I → X → Γ → 𝓞 K)
    (hf : ∀ i, A.Typed (c i).I (f i)) (d : I → ℝ) :
    rowTest c (fun i j x => f i x (e j)) (fun i j => (hf i).post (fun z => z (e j)))
      (fun i _ => d i + 0) =
    ∑ i, stamp (hf i) (d i) 0 := by
  unfold rowTest stamp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  simp only [add_zero]

theorem cost_foot {K I X Γ : Type} [Field K] [NumberField K] [Profiles]
    [Fintype I] [Finite X] [Nonempty X] [Fintype Γ] {n : ℕ} {A : Env X}
    (W : WindowPrice.System K) (S T : Test K A)
    (e : Fin n ≃ Γ) (c : I → Cut) (f : I → X → Γ → 𝓞 K)
    (hf : ∀ i, A.Typed (c i).I (f i)) (d : I → ℝ)
    (top : ℝ) (k : ℕ)
    (h : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ),
        T.read L = (∑ i, stamp (hf i) top k).read L) :
    W.C.cost (S + footing hf d top k) =
    W.C.cost (S + T + rowTest c (fun i j x => f i x (e j))
      (fun i j => (hf i).post (fun z => z (e j))) (fun i _ => d i + 0)) := by
  rw [row_stamp, footing]
  refine W.C_transfer.cost_congr fun L => ?_
  simp only [Test.read_add, h]
  rw [← sup_assoc, sup_right_comm]

end
end Erdos137.FinalPlan
