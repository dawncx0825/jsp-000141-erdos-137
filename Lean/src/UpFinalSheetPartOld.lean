import UpFinalSheetPartCatalog
import UpFinalSheetPartLengths
import UpFinalSheetPartCount
import UpFinalSheetPartFee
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
variable
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    {p_sel : Fin G} {a_base : History G (Fin m₁)} (hf : Filled p_sel.val a_base)
    (i_sel : Fin m₁) (u₀ : Fin (r₄Card J_sym n_coord))
    (x_old : {j : Fin (G * (m₁ + fillerCount A B.a_yg)) //
      candidate G m₁ (fillerCount A B.a_yg) (p_sel, i_sel) < j} → ℝ)
    (U₀ : Signals J_sym E X Z G) (P : Blueprint U₀)
    (w : U₀.J → OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
set_option quotPrecheck false
local notation "i₀" => candidate G m₁ (fillerCount A B.a_yg) (p_sel, i_sel)
local notation "d₀" => Past.old A.m i₀ x_old (gridSlotWidth B) (gridSlotWidth_pos B)
local notation "F₀" => fun j : MarkIndex U₀.J J_sym X Z =>
  OldFiberTag B p_sel u₀ (w j.1) j.2.1 j.2.2
local notation "sl₀" => fun j : MarkIndex U₀.J J_sym X Z =>
  oldFiberSlot B hf i_sel u₀ (w j.1) j.2.1 j.2.2

def gridSheet := sheet A U₀ P F₀ d₀ sl₀ (fun _ u => oldFiberAct u)

def gridPlacement {θ : ℝ} (ht : U₀.κ = exp (-θ))
    (ho : ∀ j y, U₀.old j y = sheetOldVol B p_sel (w j).1 y)
    (hgal_G : ((G + 1 : ℕ) : ℝ) * (Fintype.card (Gal(E/ℚ)) : ℝ) * (G : ℝ) ≤ (G : ℝ) ^ 80)
    (hcount : 4 * (((G+1) * (Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s +
      fillerCount A B.a_yg) : ℕ) : ℝ) ≤ (G:ℝ)^80) :
    (gridSheet B hf i_sel u₀ x_old U₀ P w).Placement d₀ (fun i => i.2.2) θ := by
  refine placement A U₀ P F₀ d₀ (fun i => i.2.2) sl₀ (fun _ u => oldFiberAct u) ht ?_ ?_ ?_ ?_
  · exact fun j u => oldFiberSlot_part B hf i_sel u₀ (w j.1) j.2.1 j.2.2 u
  · intro j
    exact (oldFiberSlot_len_sum B hf i_sel u₀ (w j.1) j.2.1 j.2.2 x_old).trans (ho _ _).symm
  · intro j
    rw [ho]
    exact sheetOldVol_abs_le B p_sel _ _ hgal_G
  · intro j
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (oldFiberTag_card_le B p_sel u₀ (w j.1) j.2.1 j.2.2)) (by norm_num : (0:ℝ) ≤ 4)).trans hcount

end Catalog
end
end Erdos137.FinalSheetAssembly
#print axioms Erdos137.FinalSheetAssembly.Catalog.gridSheet
#print axioms Erdos137.FinalSheetAssembly.Catalog.gridPlacement
