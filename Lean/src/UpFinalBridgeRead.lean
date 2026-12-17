import UpFinalBridgeBudget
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

local notation "Ω" => Rws Q.p_sel S.u₀
local notation "rs" => (Q.x_st.basal Q.p_sel Q.s₀).history
def rawLetter (i : Fin (batch G)) (w : Ω) (c : Γ₀) (y : Q.Y_res) : 𝓞 E :=
  S.coordOut P rs (twinIndex Q.p_sel S.u₀ (w,.inl (Fin.natAdd rk (e.symm c))))
    (cast Q.hY_res_eq y (w,e.symm c)) i

theorem raw_typed (i : Fin (batch G)) (w : Ω) (c : Γ₀) :
    Q.A_res.Typed (Cut.full S.J).I (rawLetter S P W Q i w c) := by
  let wd := twinIndex Q.p_sel S.u₀ (w,.inl (Fin.natAdd rk (e.symm c)))
  have h := (detTapeFleet (S.tape P rs wd) S.F_impl S.hs₀).typed PUnit.unit
  intro y y' he
  exact congrFun (h (Q.hA_res_iso.local he (w,e.symm c))) i

theorem mod_raw :
    Q.res_mod (S.k_sel i₀) =
      reserveRawTap (run₁) (fun _ => Cut.full S.J) (rawLetter S P W Q) (raw_typed S P W Q) := by
  rw [Q.hres_mod_eq]
  unfold Erdos137.FinalPlan.testPi coordModTest reserveRawTap
  simp only [map_sum,D5.pull_tap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine congrArg₂ Test.tap (Tap.ext rfl (funext fun y => ?_) rfl) rfl
  change S.coordOut P rs (twinIndex Q.p_sel S.u₀ (w,.inl (Fin.natAdd rk j)))
    (cast Q.hY_res_eq y (w,j)) i = rawLetter S P W Q i w (e j) y
  exact congrArg (fun z => S.coordOut P rs (twinIndex Q.p_sel S.u₀ (w,.inl (Fin.natAdd rk z)))
    (cast Q.hY_res_eq y (w,z)) i) (e.symm_apply_apply j).symm

theorem reserve_read (v : FinPlace E) (κ : ℝ) (L : ScaledModel v κ) :
    ((show Test E (run₁).A₂ from Q.res_base + Q.res_mod (S.k_sel i₀)) + basal (run₁).hz (run₁).d).read L = (run₁).reserve.read L := by
  rw [mod_raw S P W Q b hm hg hu pace i₀]
  exact reserveNoBasal_add_basal_read_eq (run₁) Q.x_st.mat (fun r _ => (Q.hx.test r).unit)
    (fun _ => Cut.full S.J) (fun _ => rfl) (rawLetter S P W Q) (raw_typed S P W Q)
    Q.hres_z_eq L

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.mod_raw
#print axioms Erdos137.FinalPlanSheet.reserve_read
