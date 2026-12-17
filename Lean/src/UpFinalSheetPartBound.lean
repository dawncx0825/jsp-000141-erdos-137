import UpFinalSheetPartStep
import UpFinalSheetPartStart
import UpFinalJointParams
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
theorem var_coord (P : GridPassEnv S.B) (W : WindowPrice.System E)
    {i_fill : ℕ} (hi_fill : i_fill ≤ G) {a : History G (Fin (G ^ 2))} (ha : Filled i_fill a)
    (q : Fin G → Fin (r₄Card J_sym n_coord)) :
    S.J.mass * S.top * S.r_kit.ctx.logSize (poolKit_fullExtent S.r_kit (S.a₀ q) (S.b₀ q)) ≤
      coordVar (S.tape P a q) S.F_impl S.hs₀ W (varUMod S.r_kit S.a₀ S.b₀ q) S.top +
      ((G : ℝ) ^ (-10 : ℤ) + (G : ℝ) * (G : ℝ) ^ (-10 : ℤ)) *
        ((batch G : ℝ) * S.J.mass) := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  letI : NeZero (batch G) := S.hn_kit
  letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
  have hinit := var_start S.r_kit S.F₀ S.hf_sec_mass S.B.t_top S.a₀ S.b₀ q
    (coordA_pos _ _ _ _ _ q) (Nat.succ_pos _) W S.hJ_pos S.htop_pos.le (by positivity)
    (etaCirc_pos G).le (by have := S.hJ_pos; have := NeZero.pos (batch G); have := S.hG4; positivity)
    (S.hs_open_cond q) S.hs_open_Hf (S.hδ_open_le q)
  have hstep_le : ∀ (p_site : Fin G) (a' : History G (Fin (G ^ 2))), Filled p_site.val a' →
      ∀ s' q', total S.F_impl (S.tape P a' q') (P.jointPasses p_site s' (q' p_site)) ≤
        (G : ℝ) ^ (-10 : ℤ) * ((batch G : ℝ) * S.J.mass) := by
    intro p_site a' hf s' q'
    exact (P.coordTape_step_total_le S.r_kit S.hC_kit_pos.le hz_eq (etaCirc G)
      (heightCirc G) (ellCirc G) S.hN (heightCirc_nonneg G) (ellCirc_nonneg G)
      (by rw [S.hB_top]; positivity) S.a₀ S.b₀ S.hRp_nn (by positivity) S.hR_s S.hR_a
      S.hamount_le_G41 hf s' q').trans
      (mul_le_mul_of_nonneg_right S.hϵ_quote (mul_nonneg (Nat.cast_nonneg _) S.hJ_pos.le))
  have hstep := var_step S.init₀ P.jointPasses S.F_impl S.hs₀ W
    (by rw [S.hB_top]; positivity) S.htop_pos.le S.htop_pos.le S.htop_Hf
    (by simpa [levelTop] using le_rfl)
    (fun l _ k' hpow => by
      have hd := portion_depth_le_partsDepthBound l hpow
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) S.htop_pos.le).trans S.htop_em)
    (varUMod S.r_kit S.a₀ S.b₀ q) (fun r s' i' => S.jointPasses_legal_varUMod P r s' i' q)
    hstep_le (by positivity) S.hJ_pos.le q hi_fill ha
  have hi_r : (i_fill : ℝ) ≤ (G : ℝ) := by exact_mod_cast hi_fill
  have hi := mul_le_mul_of_nonneg_right hi_r
    (by have := S.hJ_pos; positivity :
      0 ≤ (G : ℝ) ^ (-10 : ℤ) * ((batch G : ℝ) * S.J.mass))
  have hzero :
      S.J.mass * S.top * S.r_kit.ctx.logSize (poolKit_fullExtent S.r_kit (S.a₀ q) (S.b₀ q)) -
        (G : ℝ) ^ (-10 : ℤ) * ((batch G : ℝ) * S.J.mass) ≤
        coordVar (S.init₀ q) S.F_impl S.hs₀ W (varUMod S.r_kit S.a₀ S.b₀ q) S.top := hinit
  linarith only [hzero,hstep,hi]

theorem var_slice (P : GridPassEnv S.B) (W : WindowPrice.System E)
    {i_fill : ℕ} (hi_fill : i_fill ≤ G) {a : History G (Fin (G ^ 2))} (ha : Filled i_fill a)
    {Y : Type} [Fintype Y] (q : Y → Fin G → Fin (r₄Card J_sym n_coord)) :
    S.J.mass * S.top *
      (∑ j : Y, S.r_kit.ctx.logSize (poolKit_fullExtent S.r_kit (S.a₀ (q j)) (S.b₀ (q j)))) ≤
      (slicePage (fun j : Y => S.tape P a (q j)) (fun _ => S.F_impl) S.hs₀).net W
        (varAsk E Y (batch G) S.J (varUMod S.r_kit (S.a₀ ∘ q) (S.b₀ ∘ q)) S.top) +
      (Fintype.card Y : ℝ) * (((G : ℝ) ^ (-10 : ℤ) + (G : ℝ) * (G : ℝ) ^ (-10 : ℤ)) *
        ((batch G : ℝ) * S.J.mass)) := by
  rw [slicePrice, Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => S.var_coord P W hi_fill ha (q j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at h
  exact h
end SubSliceSelection
end JointSetup
end
end Erdos137.FinalPlan
#print axioms Erdos137.FinalPlan.JointSetup.var_slice
