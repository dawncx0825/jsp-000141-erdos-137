import UpFinalBridgeAtTime
import UpFinalBridgePolar
import UpFinalBridgeBudget
import UpFinalBridgeMatrices
import UpFinalSheetPartLate
namespace Erdos137.FinalPlanSheet
open Erdos137.FinalPlan Erdos137.FinalClose
open NumberField Module Filter Finset Real
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band Erdos137.Price Erdos137.Scalar.Frame
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.Calibration.Edge
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Classical BigOperators Topology

noncomputable section


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
open Erdos137.FinalSheetAssembly
open Erdos137.Price.D5 Erdos137.Calibration Erdos137.FinalStage Erdos137.FinalSheetHelpers
open Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Polar
open ProbeCalculus Cone Jets Profile Erdos137.PrimeSplit.Placement
open Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal.WindowPrice
/-- All parameters used to charge the two fees are fixed before the grid pass. -/
theorem make_sheets : MakeSheets := by
  intro F K E _ _ _ _ _ _ _ _ _ _ _ _ _ _ r hr a q i X M Z N _ ζ hζ t α _ m k
    V U fee leaves A o rows d H hi P₀ T err z hm hg hu hX hN hz hpow hZ hd herr facts
    b₀ idx fl sched s₀ bill rows₀ pout Δ₀ k₁ n C₀ hc
  refine ⟨1, ?_⟩
  intro ξ ε' hξ hε w hw ps l D_min tol htol T_kit hsub hclosed
  have hpow8 : Tendsto (fun g : ℕ => g^8) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hpow8.eventually (numeric_limit A), hpow8.eventually (card_limit A),
    hpow8.eventually (budget_limit E (Whole m k) (2*N)),
    hpow8.eventually (matrices_limit T (fun v => Matrix.of (hotRows (fl v) rows₀))
      (pureMatrix rows₀))] with g b hcard size hx
  intro G cc p e hn S
  refine ⟨gridSlotWidth S.B,gridSlotWidth_pos S.B,gridSlotWidth_le S.B,feeBudget S,
    feeThreshold S ξ err, feeThreshold_pos S hξ herr, ?_⟩
  intro P Q r₀ bands hlate hd
  obtain ⟨hres,hfee⟩ := concrete_fees S P P₀.P Q b hm hg hu ps.pace_1 hξ herr hlate
  exact at_time_closed P₀ ps S P Q b hm hg hu facts cc hcard size hx.1 hx.2 hres hfee hd

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.make_sheets
