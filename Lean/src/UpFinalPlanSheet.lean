import UpFinalBridgePolar
import UpFinalPlanJoint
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

theorem grid_of_assembly (h : MakeSheets) : GlobalGridBridge :=
  grid_of_sheets @joint_polar_setup @joint_polar_selection h

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.grid_of_assembly
