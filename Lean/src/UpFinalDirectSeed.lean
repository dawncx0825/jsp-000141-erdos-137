import UpFinalDirectPrefix
import UpFinalDirectClean
import UpFinalDirectIso
import UpFinalSheetPartPrice
import UpFinalSheetPartPage
import UpFinalBridgeSide
import UpFinalBridgeReserve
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
local notation "tq" => fun j : J₀ => S.tape P ah (actualWord S P W Q j)
local notation "F₀" => actualGroup S P W Q b hm hg hu
variable (i₀ : Fin (G^2+1))
local notation "assm" => actualAssembly S P W Q b hm hg hu (sideTest S P W Q i₀)
  (sideTest_pure S P W Q i₀) i₀

theorem live_marker :
    ((B₀).livePage F₀).marker =
      Erdos137.FinalPlan.testPi (A:=liveA S P W Q)
        (fun j => coordMarkerTest ((tq) j) S.F_impl S.hs₀) := by
  exact (congrArg (fun z => z.pull (F₀).work.loc + (F₀).work.aux)
    (actualArchive S P W Q b hm hg hu)).trans
      (sliceMarkers (tq) (fun _ => S.F_impl) S.hs₀)

theorem live_total :
    (show Test E (F₀).work.env from ((B₀).livePage F₀).marker) +
      (show Test E (F₀).work.env from
        Shadow.rawPrefix (B₀).B F₀ (Stage.start E (F₀).work.env) (S.k_sel i₀) S.top) =
      liveTest S P W Q i₀ := by
  exact (congrArg₂ (fun x y : Test E (Env.pi (liveA S P W Q)) => x + y) (live_marker S P W Q b hm hg hu) (live_prefix S P W Q b hm hg hu i₀)).trans
    (Erdos137.FinalPlan.testPi_add (A:=liveA S P W Q)
      (fun j => coordMarkerTest ((tq) j) S.F_impl S.hs₀)
      (fun j => coordModTest ((tq) j) S.F_impl S.hs₀ S.top (S.k_sel i₀)))

theorem direct_seed : assemblySeedClean (assm) 0 =
    pairedTest (liveTest S P W Q i₀) (sideTest S P W Q i₀) := by
  exact ((B₀).direct_clean F₀ W S.r_kit (S.a₀ ∘ actualWord S P W Q) (S.b₀ ∘ actualWord S P W Q)
    (actual_dvd S P W Q i₀) (sideTest S P W Q i₀) (sideTest_pure S P W Q i₀)).trans
    (congrArg (fun z => pairedTest z (sideTest S P W Q i₀)) (live_total S P W Q b hm hg hu i₀))
end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.direct_seed
