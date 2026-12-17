import UpFinalSheetPartCoord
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

theorem sumCap {α : Type} [Fintype α] {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hn : Fintype.card α ≤ n) {f : α → ℝ} (hf : ∀ i, f i ≤ c) :
    ∑ i, f i ≤ n * c := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hf i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hc

variable
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (P : GridPassEnv B)
    (f : Parts X Z × Fin n_kit → Gal(E/ℚ) → Band → ℝ)
    {p : Fin G} {a : History G (Fin m₁)} (hf : Filled p.val a)
    (z : Fin m₁)
    [Nonempty (Parts X Z)] (q : Fin G → Fin (r₄Card J_sym n_coord))
    {c : ℝ} (hc : 0 ≤ c)
set_option quotPrecheck false
local notation "i₀" => candidate G m₁ (fillerCount A B.a_yg) (p, z)
local notation "δ₀" => Past.old A.m i₀ (fun j => P.x_pos j.1) (gridSlotWidth B) (gridSlotWidth_pos B)
def rowCap : ℝ :=
  (Fintype.card (Parts X Z) : ℝ) * (n_kit *
    (((Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s + fillerCount A B.a_yg : ℕ) : ℝ) * c))
include hc in
theorem rowCap_nn : 0 ≤ rowCap B (c:=c) := by unfold rowCap; positivity

include hc hf in
theorem blankCap (hblank : symOf B.e_rk (q p) = 0)
    (hb : ∀ yu g (sl : Past.Index A.m i₀ X Z), f yu g (padded G (δ₀ sl)) ≤ c) :
    value f (coordSeq P.jointPasses (Function.update a p (some z)) q) ≤
      G * rowCap B (c:=c) + rowCap B (c:=c) := by
  have hrow (r : Fin G) (zz : Fin m₁)
    (hfill : ∀ idx, i₀ < filler G m₁ (fillerCount A B.a_yg) (r, idx))
    (s : Fin (Fintype.card J_sym + 1)) (inc : Bool)
    (hcand : inc = true → i₀ < candidate G m₁ (fillerCount A B.a_yg) (r,zz)) :
    (∑ y : Parts X Z, ∑ u : Fin n_kit, ∑ b : RowOldFiberTag B s inc y,
      rowValue B s P f r zz hfill inc hcand y u b) ≤ rowCap B (c:=c) := by
    unfold rowCap
    refine sumCap (by positivity) le_rfl (fun y => ?_)
    refine sumCap (by positivity) (Fintype.card_fin _).le (fun u => ?_)
    refine sumCap hc ?_ (fun b => hb _ _ _)
    refine (Fintype.card_le_of_injective _ (rowOldFiberEmbed_injective B s inc y)).trans_eq ?_
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [coordSeq_update _ hf, append, pastSeq f _ hf]
  apply add_le_add
  · refine sumCap (rowCap_nn B hc)
      ((Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin G))
      (fun r => ?_)
    let s := symOf B.e_rk (q r.1)
    let zz : Fin m₁ := if s = 0 then ⟨0,B.hm₁.pos⟩ else filledCandAt hf r
    have hd : P.jointPasses r.1 (filledCandAt hf r) (q r.1) =
        P.step1Passes r.1 s ++ [P.step2Pass r.1 zz s] := by
      unfold GridPassEnv.jointPasses zz s
      split <;> grind
    rw [hd,past B s P f r.1 zz (fun idx => candidate_lt_earlier_row r.2 z (.inr idx))
      (candidate_lt_earlier_row r.2 z (.inl zz))]
    exact hrow _ _ _ _ _ _
  · unfold GridPassEnv.jointPasses
    rw [if_pos hblank, live B 0 P f p _ (fun idx => before_fillers p z idx)]
    refine le_trans ?_ (hrow p ⟨0,B.hm₁.pos⟩ (fun idx => before_fillers p z idx)
      0 false (fun h => Bool.noConfusion h))
    refine Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun u _ => ?_))
    apply add_le_of_nonpos_right
    exact Finset.sum_nonpos fun g _ => Finset.sum_nonpos fun b _ =>
      False.elim (Finset.notMem_empty _ b.2)

end MarkSum
end
end Erdos137.FinalSheetAssembly
#print axioms Erdos137.FinalSheetAssembly.MarkSum.blankCap
