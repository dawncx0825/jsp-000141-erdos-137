import UpFinalBridgeGroup
import UpFinalDirectRun
import UpFinalDirectBudget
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

local notation "Z₀" => Fin (batch G) × Rws Q.p_sel S.u₀
local notation "Γ₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)
attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles

def rowDepth (j : Z₀) :=
  laneBase (m := fun _ : Fin G => r₄) Q.p_sel S.u₀ S.D₁ Q.x_st.step j.2

theorem depth_bound (j : Z₀) : rowDepth S P W Q j + R ≤ (G:ℝ)^6 := by
  have h₀ := (Half.lane_bounds (n:=r₂) Q.p_sel S.u₀ Q.x_st Q.hx
    (by positivity : 0 ≤ S.D₁) j.2).2
  have h₁ : (4:ℝ) ≤ G := by exact_mod_cast S.hG4
  have h₂ : R ≤ S.H_sel := le_max_right _ _
  have h₃ : S.H_sel ≤ (G:ℝ)^5/2 := S.hH_sel_bound
  have h₄ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) G)
  have h₅ := mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ (G:ℝ)^5)
  change rowDepth S P W Q j ≤ (G:ℝ)^5 + G * S.H_sel at h₀
  nlinarith only [h₀,h₂,h₃,h₄,h₅,show 0 ≤ (G:ℝ)^5 by positivity]

def rowWeights (j : Z₀) (_ : Whole m k) (w : Rws Q.p_sel S.u₀ × Fin (batch G)) : 𝓞 E :=
  if w.2 = j.1 then
    ∏ r ∈ (Finset.univ : Finset (Fin G)).erase Q.p_sel, Q.x_st.mat r (j.2.val r) (w.1.val r)
  else 0

theorem actual_scale :
    (U₀).scale = ((batch G:ℝ) * (Fintype.card (Rws Q.p_sel S.u₀):ℝ) * S.J.mass) := by
  change (Fintype.card (Rws Q.p_sel S.u₀):ℝ) * batch G * S.J.mass = _
  rw [mul_comm _ (batch G:ℝ)]

theorem actual_mass :
    (∑ _j : Z₀, (Cut.full S.J).J.mass) = (U₀).scale := by
  rw [actual_scale,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul]
  rfl

variable [IsTotallyComplex E] {Y : Type} [Finite Y] [Nonempty Y] {A₁ : Env Y} (U₁ : Test E A₁) (hU : U₁.Pure)
  (f : Y → (Fin (batch G) × OtherWords (m:=fun _ : Fin G => r₄Card (Whole m k) (2*N)) Q.p_sel S.u₀) ×
    (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)) → 𝓞 E) (hf : A₁.Typed S.J f)
  {top : Option (Whole m k) → ℝ} (pace : Pace o top R 1) (i₀ : Fin (G^2+1))
local notation "As" => actualAssembly S P W Q b hm hg hu U₁ hU i₀

#check f
#check hf
def actualRun : StageRun W A o (Z₀) G N (S.k_sel i₀) top R := by
  have hG : 1 ≤ (G:ℝ) := by have := S.hG4; exact_mod_cast (by omega : 1 ≤ G)
  have hsc : (0:ℝ) < ((G:ℝ)^190)⁻¹ := by positivity
  have hcap : ∀ j, rowDepth S P W Q j + R ≤ (G:ℝ)^250 :=
    fun j => (depth_bound S P W Q j).trans (pow_le_pow_right₀ hG (by decide))
  exact directRun (N:=N) (As) (fun _ : Z₀ => Cut.full S.J) (fun _ => rfl)
    (rowWeights S P W Q) f hf (rowDepth S P W Q) (fun j => Q.hd₀_nn j.2) pace hsc hcap
    (actual_mass S P W Q b hm hg hu) T Q.A_res Q.res_base Q.res_base_pure Q.res_z Q.res_z_typed

local notation "u₀'" => actualRun S P W Q b hm hg hu U₁ hU f hf pace i₀

theorem actual_run_widths :
    (u₀').p.signals.widths hζ V fee D 100 :=
  actual_widths S P W Q b hm hg hu

theorem actual_run_mean :
    (u₀').p.signals.widthMean = (𝔼 w, rowWidth S Q.p_sel w) := rfl

theorem actual_input [NeZero (S.k_sel i₀)]
    (hread : ∀ (v : FinPlace E) (L : ScaledModel v (U₀).κ),
      (tray hf (S.k_sel i₀) S.top).read L ≤ U₁.read L) :
    Nonempty (u₀').Input := by
  refine ⟨?_⟩
  unfold actualRun
  exact directInput _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hread

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.actualRun
#print axioms Erdos137.FinalPlanSheet.actual_run_widths
#print axioms Erdos137.FinalPlanSheet.actual_input
