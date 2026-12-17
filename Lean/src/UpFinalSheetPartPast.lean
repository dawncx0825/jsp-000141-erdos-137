import UpFinalSheetPartRun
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

set_option maxRecDepth 4096
namespace MarkSum
variable {R : Type} [AddCommMonoid R]

theorem pastSeq {K ι P₀ : Type} [Field K] [NumberField K] [Fintype ι]
    {G n b m₁ : ℕ} {t : ℝ} {p₀ : PUnit.{1} → P₀ → Fin b → ι}
    (f : ι → Gal(K/ℚ) → Band → R)
    (passes : Fin G → Fin m₁ → Fin n → List (Pass K ι p₀ t))
    {a : History G (Fin m₁)} {p : Fin G} (hf : Filled p.val a) (q : Fin G → Fin n) :
    value f (coordSeq passes a q) =
      ∑ r : {r : Fin G // r < p}, value f (passes r.1 (filledCandAt hf r) (q r.1)) := by
  let e : Fin p.val ≃ {r : Fin G // r < p} :=
    { toFun := fun r => ⟨⟨r.val, r.isLt.trans p.isLt⟩, r.isLt⟩
      invFun := fun r => ⟨r.val.val,r.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let go := fun i s (ys : List (Pass K ι p₀ t)) => ys ++ passes i s (q i)
  have aux (k : ℕ) (hk : k ≤ p.val) : value f (Joint.run go [] a k) =
      ∑ r : Fin k, value f (passes (e (Fin.castLE hk r)).1
        (filledCandAt hf (e (Fin.castLE hk r))) (q (e (Fin.castLE hk r)).1)) := by
    induction k with
    | zero => rw [Joint.run, empty]; simp
    | succ k ih =>
      have ht := Nat.lt_of_succ_le hk
      have he : a ⟨k,ht.trans p.isLt⟩ = some (filledCandAt hf (e ⟨k,ht⟩)) :=
        filledCandAt_spec hf (e ⟨k,ht⟩)
      rw [Joint.run, dif_pos (ht.trans p.isLt), he, Fin.sum_univ_castSucc]
      dsimp only [go]
      rw [append, ih ht.le]
      rfl
  unfold coordSeq
  rw [Joint.run_stable _ _ hf G p.isLt.le, ← Equiv.sum_comp e]
  exact aux p.val le_rfl

end MarkSum
end
end Erdos137.FinalSheetAssembly
#print axioms Erdos137.FinalSheetAssembly.MarkSum.pastSeq
