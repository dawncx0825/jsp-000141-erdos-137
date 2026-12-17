import UpFinalPlanBounds
import UpFinalPlanBox
import UpFinalStageTime
import UpFinalStageNoBasal
import UpFinalSheetHelpers
import UpJetMarkPlaced
import ScalarFramePriorMarkerCost

set_option autoImplicit false

namespace Erdos137.FinalSheetAssembly

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlan
open Erdos137.FinalStage Erdos137.FinalClose Erdos137.FinalSheetHelpers
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative

open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

set_option maxHeartbeats 2500000

namespace Catalog
variable (J K : Type) [Fintype J] [Fintype K] (F : J → Type) [∀ j, Fintype (F j)]
    (N : Type) [Fintype N]

abbrev Entries := (Σ j : J, K × F j) ⊕ N
def old : Finset (Entries J K F N) := univ.filter (fun x => x.isLeft = true)

local instance (priority := high) entryDecidable : DecidableEq (Entries J K F N) :=
  Classical.typeDecidableEq _

def labels : ↥(old J K F N)ᶜ ≃ N where
  toFun z := match z with
    | ⟨.inr i, _⟩ => i
    | ⟨.inl _, h⟩ => False.elim (by simpa [old] using h)
  invFun i := ⟨.inr i, by simp [old]⟩
  left_inv := by
    rintro ⟨(x|i),h⟩
    · simp [old] at h
    rfl
  right_inv _ := rfl

def decoded : ↥(old J K F N) ≃ (Σ j : J, K × F j) where
  toFun z := match z with
    | ⟨.inl i, _⟩ => i
    | ⟨.inr _, h⟩ => False.elim (by simpa [old] using h)
  invFun i := ⟨.inl i, by simp [old]⟩
  left_inv := by
    rintro ⟨(x|i),h⟩
    · rfl
    simp [old] at h
  right_inv _ := rfl

variable {J K F N}

theorem fiber_sum [DecidableEq J] [DecidableEq K] (j : J) (k : K) (key : Entries J K F N → J)
    (tier : Entries J K F N → K) (hkey : ∀ i, key (.inl i) = i.1)
    (htier : ∀ i, tier (.inl i) = i.2.1) (f : Entries J K F N → ℝ) :
    (∑ i ∈ (univ.filter (fun i : ↥(old J K F N) => key i.val = j)) with tier i.val = k,
      f i.val) = ∑ u : F j, f (.inl ⟨j,k,u⟩) := by
  symm
  refine Finset.sum_bij (fun u _ => (decoded J K F N).symm ⟨j,k,u⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨hkey _,htier _⟩
  · intro u _ v _ h
    exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj ((decoded J K F N).symm.injective h)).2)).2
  · rintro ⟨(⟨a,b,u⟩|i),h⟩ hi
    · have he := (mem_filter.mp (mem_filter.mp hi).1).2
      have ht := (mem_filter.mp hi).2
      change key (.inl ⟨a,b,u⟩) = j at he
      change tier (.inl ⟨a,b,u⟩) = k at ht
      rw [hkey] at he
      rw [htier] at ht
      subst j; subst k
      exact ⟨u,mem_univ _,rfl⟩
    simp [old] at h

end Catalog
end
end Erdos137.FinalSheetAssembly
#print axioms Erdos137.FinalSheetAssembly.Catalog.fiber_sum
