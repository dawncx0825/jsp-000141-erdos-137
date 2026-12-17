import UpFinalSheetPartMagnitude
import UpFinalSheetPartArchive
set_option autoImplicit false
namespace Erdos137.FinalPlan
open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlanBox Erdos137.FinalClose Erdos137.FinalStage
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical BigOperators Topology
noncomputable section
attribute [local instance] Erdos137.Relative.Joint.allProfiles
attribute [local instance] Erdos137.Calibration.pageFintype
private theorem joint_bose : Bose := by
  have := Cone.costs
  exact bose
private theorem joint_segre : Degree.SegreTheory := by
  have := Cone.costs
  exact Degree.segreTheory
attribute [local instance] joint_bose joint_segre
namespace JointSetup
section SubSliceSelection
variable {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
  [DecidableEq J_sym] [IsGalois ℚ E] {X Z M n_coord : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : J_sym → Actual E} {fee : J_sym → ℝ}
  {D_leaf : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  {A : Arrangement hζ V U fee D_leaf}
  {e_rk : Fin (rkCard J_sym n_coord) ≃
    (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym)}
  {z_pow : ℕ} {hz_eq : Z + 1 = 2 ^ z_pow}
  [NeZero (rkCard J_sym n_coord)]
  {T T_kit : Finset (FinPlace E)}
  {C₀ H_req D₀_req ε_clean : ℝ}
  {b_start l_step a_step G g τ : ℕ}
  {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
  (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p)
include S
open Erdos137.FinalSheetAssembly
set_option quotPrecheck false
local notation "fc" => fillerCount A S.B.a_yg
local notation "ix" => Erdos137.Calibration.Edge.candidate G (G^2) fc
local notation "NN" => G * (G^2 + fc)

def feePoint (d : Band) :=
  |S.J.mass * (1/d.lo * (|WindowPrice.psi (d.lo / d.hi)| + S.limitW + Real.log 2 / 2))|

def feeCeil (u : Fin NN) (x : {j // u < j} → ℝ) :=
  ∑ b : Past.Index A.m u X Z, S.feePoint
    (padded G (Past.old A.m u x (gridSlotWidth S.B) (gridSlotWidth_pos S.B) b))

theorem feeCeil_nn (u : Fin NN) (x : {j // u < j} → ℝ) :
    0 ≤ S.feeCeil u x := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem fee_one (P : GridPassEnv S.B)
    (a : History G (Fin (G ^ 2))) (q : Fin G → Fin (r₄Card J_sym n_coord))
    (yu : Parts X Z × Fin (batch G)) (σ : Gal(E/ℚ))
    {Y : Type} [Finite Y] [Nonempty Y] {N : Env Y}
    (π₀ : Y → (S.tape P a q).X) {J : Sector} (hj : J.mass = S.J.mass)
    (ht : N.Typed J (fun y => σ • (S.tape P a q).f yu (π₀ y)))
    (u : Fin NN) (x : {j // u < j} → ℝ) (b : Past.Index A.m u X Z) (height : ℝ) :
    (Prior.mark ht (padded G (Past.old A.m u x (gridSlotWidth S.B) (gridSlotWidth_pos S.B) b))
      height).fee ≤ S.feeCeil u x := by
  let d := padded G (Past.old A.m u x (gridSlotWidth S.B) (gridSlotWidth_pos S.B) b)
  refine le_trans (Prior.mark_fee ht d d height le_rfl d.pos le_rfl S.limit_nonneg ?_) ?_
  · intro τ y
    exact S.mag_norm P a q yu (π₀ y) (τ.comp σ.toRingEquiv.toRingHom)
  · rw [hj]
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun l => S.feePoint
      (padded G (Past.old A.m u x (gridSlotWidth S.B) (gridSlotWidth_pos S.B) l)))
      (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
end SubSliceSelection
end JointSetup
end
end Erdos137.FinalPlan
#print axioms Erdos137.FinalPlan.JointSetup.fee_one
