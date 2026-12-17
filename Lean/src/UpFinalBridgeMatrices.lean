import UpFinalBridgeLanes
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
set_option quotPrecheck false

variable {E : Type} [Field E] [NumberField E] {γ : Type} [Fintype γ]
local notation "n" => Fintype.card γ

def MatrixBound (G : ℕ) (L : Matrix γ γ (𝓞 E)) : Prop :=
  ∀ (e' e : Fin n ≃ γ) (hot : Bool) (τ : E →ₐ[ℚ] ℂ) i j,
  ‖τ ((placed e' e e hot L) i j : E)‖ ≤ Real.exp ((2*(G:ℝ))^2)

theorem matrix_limit (L : Matrix γ γ (𝓞 E)) :
    ∀ᶠ G : ℕ in atTop, MatrixBound G L := by
  unfold MatrixBound
  repeat' (apply Filter.eventually_all.mpr; intro)
  rename_i e' e hot τ i j
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ‖τ ((placed e' e e hot L) i j : E)‖)] with G hG
  change ‖τ ((placed e' e e hot L) i j : E)‖ ≤ (G:ℝ) at hG
  apply hG.trans
  nlinarith only [Real.add_one_le_exp ((2*(G:ℝ))^2), _root_.sq_nonneg (2*(G:ℝ)-1)]

theorem matrices_limit (T : Finset (FinPlace E)) (M : FinPlace E → Matrix γ γ (𝓞 E))
    (L : Matrix γ γ (𝓞 E)) :
    ∀ᶠ G : ℕ in atTop, (∀ v ∈ T, MatrixBound G (M v)) ∧ MatrixBound G L := by
  have h : ∀ᶠ G : ℕ in atTop, ∀ v : T, MatrixBound G (M v) :=
    Filter.eventually_all.mpr fun v => matrix_limit _
  filter_upwards [h,matrix_limit L] with G hm hp
  exact ⟨fun v hv => hm ⟨v,hv⟩,hp⟩

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.matrices_limit
