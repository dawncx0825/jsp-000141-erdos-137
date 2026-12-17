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

theorem sideOut_typed (j : Ix₀) :
    (S.coordEnv P ah (sideWord S P W Q j)).Typed S.J (S.coordOut P ah (sideWord S P W Q j)) :=
  (detTapeFleet (S.tape P ah (sideWord S P W Q j)) S.F_impl S.hs₀).typed PUnit.unit

theorem side_tray (i₀ : Fin (G^2+1)) {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) :
    (Erdos137.FinalOpen.testPi (fun j : Ix₀ =>
      tray (sideOut_typed S P W Q j) (S.k_sel i₀) S.top)).read L ≤
      (sideTest S P W Q i₀).read L := by
  unfold sideTest coordFullTest
  rw [← Erdos137.FinalPlan.testPi_add, Test.read_add]
  exact le_sup_right

theorem side_consistent {s : ℕ} (x y : sideSpace S P W Q)
    (h : ∀ (q : Ix₀) (j' : Fin (batch G)),
      modO s (S.coordOut P ah (sideWord S P W Q q) (x q) j') =
      modO s (S.coordOut P ah (sideWord S P W Q q) (y q) j')) (j : Z₀) (c : Side₀) :
    modO s (sideMix S P W Q x j c) = modO s (sideMix S P W Q y j c) := by
  unfold sideMix
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul,map_mul,h (w,c) j.1]

variable [IsTotallyComplex E] {top : Option (Whole m k) → ℝ} (pace : Pace o top R 1)
  (i₀ : Fin (G^2+1))

def concreteRun : StageRun W A o (Z₀) G N (S.k_sel i₀) top R :=
  actualRun S P W Q b hm hg hu (sideTest S P W Q i₀) (sideTest_pure S P W Q i₀)
    (sideValues S P W Q) (side_typed S P W Q) pace i₀

local notation "run₁" => concreteRun S P W Q b hm hg hu pace i₀

theorem board_side (x : (run₁).p.signals.S) (j : Z₀) (c : Side₀) :
    boardValues (run₁).B j x (sideCol c) = sideMix S P W Q x.2 j c := by
  let U := sideTest S P W Q i₀
  let p := actualAssembly S P W Q b hm hg hu U (sideTest_pure S P W Q i₀) i₀
  let f := liveColumns p (rowWeights S P W Q) (sideValues S P W Q) j
  suffices hs : ∀ inst : DecidableEq (Γ₀), letI := inst
      rowMap f (Pi.single (sideCol c) 1) x = sideMix S P W Q x.2 j c from hs _
  intro inst
  letI := inst
  rw [rowMap_single]
  cases c <;> rfl

theorem concrete_input : Nonempty (run₁).Input := by
  letI : NeZero (S.k_sel i₀) := prefixPower_ne T 0 l i₀
  let A' := fun j : Ix₀ => S.coordEnv P ah (sideWord S P W Q j)
  have hloc : (Env.pi A').Local (Env.pi A') id := fun _ _ _ h => h
  refine ⟨stageRun_input_of_pi_tray (A_q:=A') (n_q:=fun _ => batch G) (J_q:=fun _ => S.J)
    (run₁) id hloc (fun j => S.coordOut P ah (sideWord S P W Q j))
    (sideOut_typed S P W Q) ?_ ?_⟩
  · intro v L
    have heq := test_pull_id hloc (Erdos137.FinalOpen.testPi (fun j : Ix₀ =>
      tray (sideOut_typed S P W Q j) (S.k_sel i₀) S.top))
    exact (congrArg (Test.read L) heq).le.trans (side_tray S P W Q i₀ L)
  · intro x y h j c hc
    have h' (d : Side₀) :
        modO (S.k_sel i₀) (boardValues (run₁).B j x (sideCol d)) =
        modO (S.k_sel i₀) (boardValues (run₁).B j y (sideCol d)) := by
      rw [board_side,board_side]
      exact side_consistent S P W Q x.2 y.2 h j d
    rcases c with (c|c)|c
    · exact (hc c rfl).elim
    · exact h' (.inl c)
    · exact h' (.inr c)

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.concreteRun
#print axioms Erdos137.FinalPlanSheet.concrete_input
