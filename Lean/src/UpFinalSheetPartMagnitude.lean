import UpFinalSheetPartNonneg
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

def mag : ℝ := by
  let C_b := (exists_basis_arch_const (RingOfIntegers.basis E)).choose
  let B_arch := basisSumSup E
  exact Real.log (max 1 (C_b * (max 1 S.C_kit +
      (G : ℝ) * ((fillerCount A S.B.a_yg + 1 : ℕ) : ℝ) * B_arch))) +
      (G : ℝ) * (S.R_p + meshMaxVol A) + (G:ℝ)^41 +
      (((fillerCount A S.B.a_yg + 1 : ℕ) : ℝ) * (S.R_p + max 0 S.C_alloc) + S.R_p)

def limitW := Real.log (max 1 (basisSumSup E * Real.exp S.mag))

theorem limit_nonneg : 0 ≤ S.limitW := Real.log_nonneg (le_max_left ..)

theorem mag_norm (P : GridPassEnv S.B)
    (a : History G (Fin (G ^ 2))) (q : Fin G → Fin (r₄Card J_sym n_coord))
    (yu : Parts X Z × Fin (batch G)) (x : (S.tape P a q).X) (σ : E →+* ℂ) :
    ‖σ ((S.tape P a q).f yu x : E)‖ ≤ Real.exp S.limitW := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  letI : NeZero (batch G) := S.hn_kit
  letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
  let u := S.tape P a q
  let b := RingOfIntegers.basis E
  have hsize : Output.size b u ≤ S.mag :=
    P.coordTape_size_le S.r_kit S.f_sec S.a₀ S.b₀ S.hRp_nn
      (by positivity) S.hR_s S.hR_a S.hamount_le_G41 a q
  have hw : Within b (Output.size b u) (u.f yu x) :=
    Shadow.fits b (n:=1) (fun z : (Parts X Z × Fin (batch G)) × u.X => fun _ => u.f z.1 z.2)
      (yu,x) 0
  have hb := within_norm_le b (Within.mono b hw hsize) σ
  unfold limitW
  rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
  exact hb.trans ((mul_le_mul_of_nonneg_right (basisSum_le_basisSumSup σ)
    (Real.exp_pos _).le).trans (le_max_right _ _))

end SubSliceSelection
end JointSetup
end
end Erdos137.FinalPlan
#print axioms Erdos137.FinalPlan.JointSetup.mag_norm
