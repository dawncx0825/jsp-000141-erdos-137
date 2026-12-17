import UpFinalBridgeOuter
import UpFinalJointData
import UpFinalSheetPartRead
import UpFinalSheetPartSignals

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

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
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

/-- The selected symbol has discount zero. This yields a common width
for all live signals on each row. -/
def rowWidth (p' : Fin G) (w : Rws p' S.u₀) : ℝ :=
  (S.W_0 + ∑ r : Fin G, discount rk S.D₀_res (w.1 r)) + (G:ℝ)^(-1:ℤ)

theorem amount_live (p' : Fin G) (w : Rws p' S.u₀) (j : Whole m k) :
    let q' := liveWord S.B.e_rk p' S.u₀ w j
    Pool.amount S.v_kit T_kit (batch G) (S.denom * S.d_kit)
      (S.denom * S.a₀ q') (S.denom * S.b₀ q') = rowWidth S p' w - (G:ℝ)^(-1:ℤ) := by
  intro q'
  rw [S.hamount_exact, rowWidth, add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only [q',liveWord]
  by_cases hu : u = p'
  · subst u
    rw [plain_at, w.property]
    exact (discount_piece12 _ _ _).trans (discount_zero _ _).symm
  · rw [plain_off _ _ _ _ _ hu]

theorem amount_lower (q' : Fin G → Fin r₄) :
    (G:ℝ)^39 ≤ Pool.amount S.v_kit T_kit (batch G) (S.denom * S.d_kit)
      (S.denom * S.a₀ q') (S.denom * S.b₀ q') := by
  rw [S.hamount_exact]
  have hG : (4:ℝ) ≤ G := by exact_mod_cast S.hG4
  have hp : (G:ℝ)^2 ≤ (G:ℝ)^39 :=
    pow_le_pow_right₀ (by linarith only [hG]) (by decide)
  have hw : (G:ℝ)^40 ≤ S.W_0 := S.hW₀_lo
  have hD : S.D₀_res ≤ (G:ℝ) := S.hD₀_le
  have hs : (∑ r : Fin G, -(G:ℝ)) ≤ ∑ r : Fin G, discount rk S.D₀_res (q' r) :=
    Finset.sum_le_sum fun r _ => (neg_le_neg hD).trans (discount_bounds rk S.hD₀_pos.le _).1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  nlinarith only [hs,hw,hp,mul_le_mul_of_nonneg_right hG (by positivity : (0:ℝ) ≤ (G:ℝ)^39)]

theorem width_range (p' : Fin G) (w : Rws p' S.u₀) :
    (G:ℝ)^39 ≤ rowWidth S p' w ∧ rowWidth S p' w ≤ (G:ℝ)^41 + 1 := by
  have hG : (1:ℝ) ≤ G := by have := S.hG4; exact_mod_cast (by omega : 1 ≤ G)
  rw [rowWidth, ← S.hamount_exact w.1, zpow_neg_one]
  exact ⟨(amount_lower S _).trans (le_add_of_nonneg_right (by positivity)),
    add_le_add (S.hamount_le_G41 _) (inv_le_one_of_one_le₀ hG)⟩

variable (P : GridPassEnv S.B) (W : WindowPrice.System E) (Q : JointSelection S P W)
theorem mean_rate (j : ℕ) :
    (Module.finrank ℚ E:ℝ) * ((𝔼 w, rowWidth S Q.p_sel w) - Real.log j) =
      (S.Cf P).offset Q.p_sel j + Module.finrank ℚ E * (G:ℝ)^(-1:ℤ) := by
  letI : Nonempty (Rws Q.p_sel S.u₀) := ⟨⟨fun _ => S.u₀,rfl⟩⟩
  rw [Q.hCf_offset_eq]
  unfold rowWidth
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  ring
end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.amount_live
#print axioms Erdos137.FinalPlanSheet.amount_lower
#print axioms Erdos137.FinalPlanSheet.width_range
#print axioms Erdos137.FinalPlanSheet.mean_rate
