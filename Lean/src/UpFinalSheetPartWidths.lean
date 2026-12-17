import UpFinalSheetPartTags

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

/-- History-independent grid slot width function `w : Fin N_grid → ℝ` for `Past.old`. -/
def gridSlotWidth
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (u : Fin (G * (m₁ + fillerCount A B.a_yg))) : ℝ :=
  match (rowIndex G m₁ (fillerCount A B.a_yg)).symm u with
  | (_, .inl _) => 1
  | (_, .inr idx) => fillerWidth A B.a_yg B.hr_ord B.hT idx

theorem gridSlotWidth_pos
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (u : Fin (G * (m₁ + fillerCount A B.a_yg))) :
    0 < gridSlotWidth B u := by
  unfold gridSlotWidth
  rcases (rowIndex G m₁ (fillerCount A B.a_yg)).symm u with ⟨_, _ | idx⟩
  · exact zero_lt_one
  · exact fillerWidth_pos A B.a_yg B.hr_ord B.hT idx

theorem gridSlotWidth_le
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (u : Fin (G * (m₁ + fillerCount A B.a_yg))) :
    gridSlotWidth B u ≤ (G : ℝ) / 2 := by
  unfold gridSlotWidth
  rcases (rowIndex G m₁ (fillerCount A B.a_yg)).symm u with ⟨_, _ | idx⟩
  · have hG4 : (4 : ℝ) ≤ (G : ℝ) := by exact_mod_cast B.hG
    linarith
  · exact fillerWidth_le A B.a_yg B.hr_ord B.hT B.hord B.hincr idx

@[simp] theorem gridSlotWidth_filler
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (r : Fin G) (idx : Fin (fillerCount A B.a_yg)) :
    gridSlotWidth B (filler G m₁ (fillerCount A B.a_yg) (r, idx)) =
      fillerWidth A B.a_yg B.hr_ord B.hT idx := by
  unfold gridSlotWidth
  have h : (rowIndex G m₁ (fillerCount A B.a_yg)).symm
      (filler G m₁ (fillerCount A B.a_yg) (r, idx)) = (r, .inr idx) :=
    (rowIndex G m₁ (fillerCount A B.a_yg)).symm_apply_apply (r, .inr idx)
  rw [h]

theorem pastOld_filler_eq_interval {t : ℝ} {N_grid X Z : ℕ} (m : Mesh t)
    (i₀ : Fin N_grid) (x : {j : Fin N_grid // i₀ < j} → ℝ)
    (w : Fin N_grid → ℝ) (hw : ∀ j, 0 < w j)
    (u : {j : Fin N_grid // i₀ < j}) (y : Parts X Z)
    {w₀ : ℝ} (hw_eq : w u.1 = w₀) (hw₀ : 0 < w₀) :
    Past.old m i₀ x w hw (u, .inr (), y) =
      interval (Real.log (portion y) + x u) w₀ hw₀ := by
  ext
  · simp only [Past.old, Past.shape, Sum.elim_inr, Band.lo_scale, mul_one, interval,
      Real.exp_add, Real.exp_log (portion_pos y)]
  · simp only [Past.old, Past.shape, Sum.elim_inr, Band.hi_scale, interval, hw_eq]
    rw [Real.exp_add, Real.exp_add, Real.exp_log (portion_pos y)]

end
end Erdos137.FinalSheetAssembly

#print axioms Erdos137.FinalSheetAssembly.gridSlotWidth_pos
#print axioms Erdos137.FinalSheetAssembly.gridSlotWidth_le
#print axioms Erdos137.FinalSheetAssembly.gridSlotWidth_filler
#print axioms Erdos137.FinalSheetAssembly.pastOld_filler_eq_interval
