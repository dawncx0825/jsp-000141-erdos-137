import UpFinalBridgeBoard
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

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    [Field E] [NumberField E] [Algebra F E] [Algebra K E]
    [IsGalois ℚ E]
    {r : 𝓞 F} (hr : r ^ 2 = 3) (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    {X Z N M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j, LeafData hζ t X Z (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    (L : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (P₀ : Joint.Common E) (s₀ : GraphScale (Whole m k) (Whole m k))
    {T : Finset (FinPlace E)} (bill : FinPlace E → ℝ)
    {C ξ ε' err w R : ℝ} {l G g z : ℕ}
    [NeZero (rkCard (Whole m k) (2*N))]
    {e : Fin (rkCard (Whole m k) (2*N)) ≃
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))}
    {hz : Z+1=2^z} {T_kit : Finset (FinPlace E)} {C₀ D_min tol : ℝ}
    {p : Option (Fin (Fintype.card (Whole m k) + 1)) → Nat.Primes}
    (S : JointSetup A e z hz T T_kit C₀ R D_min tol 0 l 1 G g (G^2) p)
local notation "rk" => rkCard (Whole m k) (2*N)
local notation "r₂" => r₂Card (Whole m k) (2*N)
local notation "r₄" => r₄Card (Whole m k) (2*N)
local notation "Rws" => OtherWords (m := fun _ : Fin G => r₄)


variable (P : GridPassEnv S.B) (W : WindowPrice.System E) (Q : JointSelection S P W)
    (b : Numeric A G)
    (hm : M.Prime) (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Erdos137.Up.good K M)

attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
local notation "U₀" => actualSignals S P W Q b hm hg hu

local notation "B₀" => actualSheet S P W Q b hm hg hu
local notation "J₀" => Rws Q.p_sel S.u₀ × Whole m k

local notation "Z₀" => Fin (batch G) × Rws Q.p_sel S.u₀
local notation "Γ₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)
attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles


local notation "Side₀" => Side (Whole m k) (2*N)
local notation "Ix₀" => Rws Q.p_sel S.u₀ × Side₀
local notation "ah" => (Q.x_st.basal Q.p_sel Q.i_sel).history

open Erdos137.FinalSheetHelpers

variable [IsTotallyComplex E] {top : Option (Whole m k) → ℝ} (pace : Pace o top R 1)
  (i₀ : Fin (G^2+1))

local notation "run₁" => concreteRun S P W Q b hm hg hu pace i₀


local notation "u" => concreteRun S P W Q b hm hg hu pace
local notation "U₁" => sideTest S P W Q i₀
local notation "p₁" => actualAssembly S P W Q b hm hg hu U₁ (sideTest_pure S P W Q i₀) i₀

local notation "B" => ((u) 0).p.signals
local notation "fc" => fillerCount A S.B.a_yg
local notation "r₀" => Erdos137.Calibration.Edge.candidate G (G^2) fc (Q.p_sel,Q.i_sel)
local notation "x₀" => fun j : {j // r₀ < j} => P.x_pos j.1
local notation "d₀" => Past.old A.m r₀ x₀ (gridSlotWidth S.B) (gridSlotWidth_pos S.B)

theorem concrete_layout (hc : CardBounds A G) :
    Nonempty (OldLayout hζ V U fee D A d₀ (fun j => j.2.2) (-P.x_pos r₀) (run₁).p) :=
  ⟨actualLayout S P W Q b hm hg hu U₁ (sideTest_pure S P W Q i₀) i₀ hc⟩

theorem concrete_stage (cc : Control A T l rk G D_min R ξ ε' err tol)
    (hfee : (B).κ * Q.res_base.fee ≤ ξ/2 * (B).scale) :
    ∃ res : ReserveSteps W (G^2) T (B).κ (B).scale ξ S.k_full,
      (∀ j : Fin (G^2+1), S.k_full j * (Carry.support T)^l ∣ S.k_full (j.val + res.a)) ∧
      (∀ j, ∀ v ∈ T, res.gap j v = ((u) j).gap (S.k_full (j.val + res.a)) v) := by
  let res := actualReserve S P W Q b hm hg hu (sideTest S P W Q 0) (sideTest_pure S P W Q 0)
    (sideValues S P W Q) (side_typed S P W Q) pace hfee cc.reserve
  exact ⟨res,cc.step,fun _ _ _ => rfl⟩

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.concrete_layout
#print axioms Erdos137.FinalPlanSheet.concrete_stage
