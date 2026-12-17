import UpFinalSheetPartLiveFee
import UpFinalSheetPartSideFee
import UpFinalSheetPartError
import UpFinalBridgeInput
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
local notation "n₀" => G * (G^2 + fc)
local notation "nr" => maxRows (G:=G) (m:=m) (k:=k) (N:=N)
local notation "rows" => Rws Q.p_sel S.u₀

def feeBudget (i : Fin n₀) (x : {j // i < j} → ℝ) :=
  max (liveBudget S i x + ((nr : ℝ) * Fintype.card (Side₀) * S.feeBlank i x))
    ((nr:ℝ) * (rk:ℝ) * S.feeBlank i x)

def feeThreshold (ξ err : ℝ) :=
  min (ξ / 2) (err / 4) * ((batch G:ℝ) * S.J.mass)

theorem feeThreshold_pos (hξ : 0 < ξ) (herr : 0 < err) : 0 < feeThreshold S ξ err := by
  have := S.hJ_pos
  have := S.hn_kit.pos
  unfold feeThreshold
  positivity

theorem auxFee_cap :
    (run₁).c.aux.fee ≤ feeBudget S r₀ x₀ := by
  rw [stageRun_aux_fee_eq]
  refine le_trans ?_ (le_max_left _ _)
  refine add_le_add (liveFee S P W Q b hm hg hu) ((sideFee S P W Q i₀).trans ?_)
  rw [Fintype.card_prod, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (maxRows_le S P W Q)) (Nat.cast_nonneg _))
    (S.feeBlank_nn _ _)

theorem resFee_cap :
    Q.res_base.fee ≤ feeBudget S r₀ x₀ := by
  refine (resFee S P W Q).trans (le_trans ?_ (le_max_right _ _))
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (maxRows_le S P W Q)) (Nat.cast_nonneg _))
    (S.feeBlank_nn _ _)

theorem concrete_fees (hξ : 0 < ξ) (herr : 0 < err)
    (hlate : Real.exp (P.x_pos r₀) * max (feeBudget S r₀ x₀) 0 ≤ feeThreshold S ξ err) :
    (B).κ * Q.res_base.fee ≤ ξ / 2 * (B).scale ∧
    ∀ j, (B).κ * ((u) j).c.aux.fee ≤ err / 4 * (B).scale := by
  have hk : (B).κ = Real.exp (P.x_pos r₀) := actualKappa S P W Q b hm hg hu
  have hs : (batch G : ℝ) * S.J.mass ≤ (B).scale := by
    change _ ≤ (U₀).scale
    rw [actual_scale]
    have hr : Nonempty (rows) := ⟨⟨fun _ => S.u₀,rfl⟩⟩
    apply mul_le_mul_of_nonneg_right _ S.hJ_pos.le
    exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      (by exact_mod_cast (show 1 ≤ Fintype.card (rows) from Fintype.card_pos))
  have hle {x y : ℝ} (hx : x ≤ feeBudget S r₀ x₀) (hy : min (ξ/2) (err/4) ≤ y) :
      (B).κ * x ≤ y * (B).scale := by
    rw [hk]
    refine (mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) (Real.exp_pos _).le).trans
      (hlate.trans ?_)
    exact mul_le_mul hy hs (mul_nonneg (Nat.cast_nonneg _) S.hJ_pos.le)
      (le_trans (by positivity) hy)
  exact ⟨hle (resFee_cap S P W Q) (min_le_left _ _),
    fun j => hle (auxFee_cap S P W Q b hm hg hu pace j) (min_le_right _ _)⟩

theorem concrete_errors (hc : Fintype.card (Whole m k) ≤ G) :
    0 ≤ (run₁).p.ε + (run₁).p.δ + ((run₁).p.F.work.join (run₁).p.Y).err ∧
    (run₁).p.ε + (run₁).p.δ + ((run₁).p.F.work.join (run₁).p.Y).err ≤
      (run₁).p.B.scale * ((G:ℝ)^106) :=
  ⟨actualError_nonneg S P W Q b hm hg hu (U₁) (sideTest_pure S P W Q i₀) i₀,
   actualError_budget S P W Q b hm hg hu (U₁) (sideTest_pure S P W Q i₀) i₀ hc⟩

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.concrete_fees
#print axioms Erdos137.FinalPlanSheet.concrete_errors
