import UpFinalBridgeOuter
import UpFinalJointData
import UpFinalSheetHelpers

namespace Erdos137.FinalPlanSheet
open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Calibration Erdos137.Calibration.Edge
open Erdos137.FinalPlan Erdos137.FinalStage Erdos137.FinalClose
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra F E] [Algebra K E]
    [IsGalois ℚ E] [IsTotallyComplex E]
    {r : 𝓞 F} (hr : r ^ 2 = 3) (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    {X Z N M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j, LeafData hζ t X Z (V j) (fee j)}
    {A : Arrangement hζ V U fee D} (o : Option (Whole m k) → ℕ)
    (L : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (P₀ : Joint.Common E) (s₀ : GraphScale (Whole m k) (Whole m k))
    (T : Finset (FinPlace E)) (bill : FinPlace E → ℝ)
    {C ξ ε' err w R : ℝ} {l G g z : ℕ}
    [DecidableEq (Whole m k)] [NeZero (rkCard (Whole m k) (2*N))]
    {e : Fin (rkCard (Whole m k) (2*N)) ≃
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))}
    {hz : Z+1=2^z} {T_kit : Finset (FinPlace E)} {C₀ D_min tol : ℝ}
    {p : Option (Fin (Fintype.card (Whole m k) + 1)) → Nat.Primes}
    (S : JointSetup A e z hz T T_kit C₀ R D_min tol 0 l 1 G g (G^2) p)
local notation "fc" => fillerCount A S.B.a_yg
local notation "NN" => G * (G^2 + fc)
local notation "ix" => Erdos137.Calibration.Edge.candidate G (G^2) fc

/-- Only the prefix preceding the selected row contributes old marks.
The schedule and all fee bounds are chosen before the random grid. -/
def PerSetup (C ξ ε' err w : ℝ) : Prop :=
  ∃ (width : Fin NN → ℝ) (hpos : ∀ u, 0 < width u),
  (∀ u, width u ≤ (G:ℝ)/2) ∧
  ∃ (budget : ∀ u : Fin NN, ({j // u < j} → ℝ) → ℝ) (bound : ℝ), 0 < bound ∧
  ∀ (P : GridPassEnv S.B) (Q : JointSelection S P P₀.P),
    let r₀ := ix (Q.p_sel,Q.i_sel)
    let bands := (Past.old A.m r₀ (fun j => P.x_pos j.1) width hpos : Past.Index A.m r₀ X Z → Band)
    exp (P.x_pos r₀) * max (budget r₀ (fun j => P.x_pos j.1)) 0 ≤ bound →
    (∑ b, (bands b).len) + Fintype.card (Past.Index A.m r₀ X Z) * (log t + 3) ≤ (G:ℝ)^80 →
    StageRun.atTime (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr L P₀ s₀ T bill
      1 C ξ ε' err w l G 100 R bands (fun b => b.2.2) (-P.x_pos r₀)

theorem witness_of_selection
    (count : Fintype.card ((↥A.m.s ⊕ Unit) × Parts X Z) ≤ G)
    (sel : ∀ P : GridPassEnv S.B, Nonempty (JointSelection S P P₀.P))
    (data : PerSetup hr a q i o L P₀ s₀ T bill S C ξ ε' err w) :
    Nonempty (GridAtTimeWitness hr a q i A o L P₀ s₀ T bill 1 C ξ ε' err w l G 100 R
      (Fintype.card (Whole m k)+1) p) := by
  obtain ⟨width,hpos,hwidth,budget,bound,hbound,h⟩ := data
  rw [← S.hB_p]
  refine witness_of_grid hr a q i o L P₀ s₀ T bill S.B S.hsize S.hr' count
    width hpos hwidth budget bound hbound ?_
  intro P hlate hband
  obtain ⟨Q⟩ := sel P
  exact ⟨(Q.p_sel,Q.i_sel),h P Q (hlate _) (hband _)⟩

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.witness_of_selection
