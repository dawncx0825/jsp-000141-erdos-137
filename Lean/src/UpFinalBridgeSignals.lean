import UpFinalBridgeOffset
import UpFinalBridgeFit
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
set_option maxHeartbeats 1800000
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

theorem rms_slack (b : Numeric A G) (j' : Fin G → Fin r₄) (y : Parts X Z) :
    let n := fillerCount A S.B.a_yg + 1
    let E_max := (n:ℝ) * Real.exp (S.R_p + max 0 S.C_alloc) ^ n * (Real.exp S.R_p * basisSumSup E)
    let A_q := Pool.amount S.v_kit T_kit (batch G) (S.denom * S.d_kit)
      (S.denom * S.a₀ j') (S.denom * S.b₀ j')
    (1 + (G:ℝ)^2) * ((G:ℝ) * E_max)^2 ≤
      (G:ℝ)^(-2:ℤ) * Real.exp (portion y * A_q + Width.sphereTerm E + (G:ℝ)^(-2:ℤ))^2 := by
  intro n E_max A_q
  have hn : (n:ℝ) ≤ (G:ℝ)+1 := by
    dsimp only [n]
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.cast_le.mpr S.hf₁_le) _
  exact control_exp (by exact_mod_cast S.hG4) (basisSumSup_nonneg E) b.basis S.hCall_upper
    S.hRp_upper b.sphere hn (portion_pos y).le (b.large y) (amount_lower S j')

attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
set_option maxHeartbeats 3800000

def actualSignals : Signals (Whole m k) E X Z G :=
  letI := S.hn_kit
  letI := parts_nonempty X Z
  mkSheetSignals hζ hm hg hu P S.r_kit S.f_sec S.J S.hf_sec_mass S.hJ_pos S.a₀ S.b₀
    S.hRp_nn S.hR_s S.hR_a (by have := S.hG4; omega)
    (p_sel := Q.p_sel) (a_base := Q.x_st.history) Q.hx.used Q.i_sel S.u₀
    (rowWidth S Q.p_sel)
    (fun w j => (amount_live S Q.p_sel w j).le)
    (fun y => slack_portion (by exact_mod_cast S.hG4) (b.large y))
    (fun w j y => rms_slack S b (liveWord S.B.e_rk Q.p_sel S.u₀ w j) y)

theorem actual_widths [IsTotallyComplex E] :
    (actualSignals S P W Q b hm hg hu).widths hζ V fee D 100 := by
  letI := S.hn_kit
  letI := parts_nonempty X Z
  exact mkSheetSignals_widths hζ hm hg hu P S.r_kit S.f_sec S.J S.hf_sec_mass S.hJ_pos S.a₀ S.b₀
    S.hRp_nn S.hR_s S.hR_a (by have := S.hG4; omega)
    (p_sel := Q.p_sel) (a_base := Q.x_st.history) Q.hx.used Q.i_sel S.u₀
    (rowWidth S Q.p_sel)
    (fun w j => (amount_live S Q.p_sel w j).le)
    (fun y => slack_portion (by exact_mod_cast S.hG4) (b.large y))
    (fun w j y => rms_slack S b (liveWord S.B.e_rk Q.p_sel S.u₀ w j) y)
    100 (fun w j y => (offset_bound S b Q.p_sel w j y).1)
    (fun w j y => (offset_bound S b Q.p_sel w j y).2)

theorem actual_mean :
    (actualSignals S P W Q b hm hg hu).widthMean = (𝔼 w, rowWidth S Q.p_sel w) := by
  rfl
end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.actualSignals
#print axioms Erdos137.FinalPlanSheet.actual_widths
#print axioms Erdos137.FinalPlanSheet.actual_mean
