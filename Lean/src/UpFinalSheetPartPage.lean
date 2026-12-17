import UpFinalSheetPartArchive
import UpFinalBridgeGroup
import UpFinalDirect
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
open Erdos137.FinalSheetAssembly Erdos137.FinalPlanSetup Erdos137.FinalOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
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
    {A : Arrangement hζ V U fee D} (o : Option (Whole m k) → ℕ)
    (L : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (P₀ : Joint.Common E) (s₀ : GraphScale (Whole m k) (Whole m k))
    {T : Finset (FinPlace E)} (bill : FinPlace E → ℝ)
    {C ξ ε' err w R : ℝ} {l G g z : ℕ}
    [DecidableEq (Whole m k)] [NeZero (rkCard (Whole m k) (2*N))]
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

local notation "F₀" => actualGroup S P W Q b hm hg hu
open Erdos137.FinalSheetAssembly.MarkSum
local notation "tq" => fun j : J₀ => S.tape P (Q.x_st.basal Q.p_sel Q.i_sel).history
      (actualWord S P W Q j)
local notation "r₀" => Erdos137.Calibration.Edge.candidate G (G^2) (fillerCount A S.B.a_yg)
  (Q.p_sel,Q.i_sel)
local notation "C₀'" => actualBlueprint S P W Q b hm hg hu

theorem actualKappa : (U₀).κ = Real.exp (P.x_pos r₀) := by
  change Real.exp (- - P.x_pos r₀) = _
  rw [neg_neg]

theorem actualArchive : Track.archive (B₀).track =
    Erdos137.FinalPlan.testPi (fun j : J₀ => ((tq) j).marks) := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  refine (gridArchive S.B P (p:=Q.p_sel) (a:=Q.x_st.history) Q.hx.used Q.i_sel S.u₀ U₀
    C₀' (fun x => x) (actualKappa S P W Q b hm hg hu)).trans ?_
  unfold Erdos137.FinalPlan.testPi
  refine Finset.sum_congr rfl fun j _ => ?_
  let q := actualWord S P W Q j
  let d := coordSeq P.jointPasses (Q.x_st.basal Q.p_sel Q.i_sel).history q
  letI : IsEmpty (S.init₀ q).U := inferInstanceAs (IsEmpty Empty)
  let proj := Erdos137.FinalPlan.localPi (fun j : J₀ => ((tq) j).A) j
  refine Eq.trans ?_ (congrArg (Test.pull proj) (archive_of_empty (S.init₀ q) d)).symm
  unfold MarkSum.value
  erw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold markFun
  have he : (U₀).H = S.B.t_top := S.hB_top.symm
  rw [he]
  simp only [Prior.mark, Test.win, Test.pull_run, Cmd.pull, Win.pull]
  rfl

theorem actualCost : archivedCost (B₀).track univ =
    ∑ j : J₀, Alphabet.capacity (fun p : Parts X Z × Fin (batch G) => S.f_sec p.1)
      ((tq) j).key ((tq) j).bands ((tq) j).top := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  refine (gridCost S.B P (p:=Q.p_sel) (a:=Q.x_st.history) Q.hx.used Q.i_sel S.u₀ U₀
    C₀' (fun x => x) (actualKappa S P W Q b hm hg hu)).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  let q := actualWord S P W Q j
  let d := coordSeq P.jointPasses (Q.x_st.basal Q.p_sel Q.i_sel).history q
  letI : IsEmpty (S.init₀ q).U := inferInstanceAs (IsEmpty Empty)
  refine Eq.trans ?_ (capacity_of_empty (S.init₀ q) d).symm
  unfold MarkSum.value
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold priceFun
  have he : (U₀).H = S.B.t_top := S.hB_top.symm
  rw [he]
  rfl

theorem actualPage : (B₀).livePage F₀ = slicePage (tq) (fun _ => S.F_impl) S.hs₀ :=
  congrArg₂ (page F₀) (actualArchive S P W Q b hm hg hu) (actualCost S P W Q b hm hg hu)
end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.actualPage
