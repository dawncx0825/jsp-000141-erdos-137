import UpFinalSheetPartRowSum
import UpFinalSheetPartPast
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
variable
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (P : GridPassEnv B)
    (f : Parts X Z × Fin n_kit → Gal(E/ℚ) → Band → R)
    {p : Fin G} {a : History G (Fin m₁)} (hf : Filled p.val a)
    (z : Fin m₁) (v : Fin (r₄Card J_sym n_coord))
    (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p v)
    (i : J_sym)
set_option quotPrecheck false
local notation "i₀" => candidate G m₁ (fillerCount A B.a_yg) (p, z)
local notation "δ₀" => Past.old A.m i₀ (fun j => P.x_pos j.1) (gridSlotWidth B) (gridSlotWidth_pos B)
local notation "s₀" => (Fintype.equivFin J_sym i).succ
local notation "st" r => symOf B.e_rk (w.1 (Subtype.val r))

def oldValue (y : Parts X Z) (u : Fin n_kit) (b : OldFiberTag B p v w i y) :=
  f (y,u) (oldFiberAct b) (padded G (δ₀ (oldFiberSlot B hf z v w i y b)))

local notation "oldSum" => oldValue B P f hf z v w i
variable [Nonempty (Parts X Z)]
    (q : Fin G → Fin (r₄Card J_sym n_coord))
    (ht : ∀ r : Fin G, r < p → symOf B.e_rk (q r) = symOf B.e_rk (w.1 r))
    (hc : symOf B.e_rk (q p) = (Fintype.equivFin J_sym i).succ)

include ht in
theorem prefixValue :
    value f (coordSeq P.jointPasses a q) =
      ∑ y : Parts X Z, ∑ u : Fin n_kit, ∑ r : {r : Fin G // r < p},
        ∑ b : RowOldFiberTag B (st r) true y, oldSum y u (.inr ⟨r,b⟩) := by
  rw [pastSeq f _ hf]
  have hr (r : {r : Fin G // r < p}) :
      value f (P.jointPasses r.1 (filledCandAt hf r) (q r.1)) =
        ∑ y : Parts X Z, ∑ u : Fin n_kit,
          ∑ b : RowOldFiberTag B (st r) true y, oldSum y u (.inr ⟨r,b⟩) := by
    let zz : Fin m₁ := if (st r) = 0 then ⟨0,B.hm₁.pos⟩ else filledCandAt hf r
    have hd : P.jointPasses r.1 (filledCandAt hf r) (q r.1) =
        P.step1Passes r.1 (st r) ++ [P.step2Pass r.1 zz (st r)] := by
      unfold GridPassEnv.jointPasses zz
      rw [ht _ r.2]
      split <;> grind
    rw [hd]
    exact past B (st r) P f r.1 zz
      (fun idx => candidate_lt_earlier_row r.2 z (.inr idx))
      (candidate_lt_earlier_row r.2 z (.inl zz))
  simp_rw [hr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact Finset.sum_comm

include ht hc in
theorem coordValue :
    value f (coordSeq P.jointPasses (Function.update a p (some z)) q) =
      ∑ y : Parts X Z, ∑ u : Fin n_kit,
        ((∑ b : OldFiberTag B p v w i y, oldSum y u b) +
          ∑ l : A.m.Marked ((D_leaf i).V y), activeValue B P f p z y u l.1 l.2.1) := by
  have hd : P.jointPasses p z (q p) = P.step1Passes p s₀ ++ [P.step2Pass p z s₀] := by
    unfold GridPassEnv.jointPasses
    rw [hc, if_neg (Fin.succ_ne_zero _)]
  rw [coordSeq_update _ hf, append, hd, live B s₀ P f p z (fun idx => before_fillers p z idx),
    prefixValue B P f hf z v w i q ht, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold OldFiberTag
  erw [Fintype.sum_sum_type]
  rw [← add_assoc, add_comm (∑ _ : {r : Fin G // r < p}, _)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · erw [Fintype.sum_sigma]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun g _ => ?_
    let f₀ := fun j : J_sym => ∑ x : ↥(A.m.active ((D_leaf j).V y) g),
      activeValue B P f p z y u g x.1
    exact congrArg f₀ ((Fintype.equivFin J_sym).symm_apply_apply i)

end MarkSum
end
end Erdos137.FinalSheetAssembly
#print axioms Erdos137.FinalSheetAssembly.MarkSum.coordValue
