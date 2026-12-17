import UpFinalSheetPartBound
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

theorem stage_nonneg {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    {A : Env X} (W : WindowPrice.System K) (s : Shadow.Stage K A) :
    0 ≤ s.err := by
  refine W.C_transfer'.le (.const 0) (.const s.err) ?_
  rintro ⟨L,_⟩
  change 0 ≤ s.err
  obtain ⟨h₁,h₂⟩ := s.balance L (zero_le_one : (0:ℝ) ≤ 1) ⊥
  have h := Asymptotic.const_le.mp (le_of_add_le_add_left (h₁.trans h₂))
  simpa only [one_mul, le_add_iff_nonneg_right] using h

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
theorem var_err (P : GridPassEnv S.B) (W : WindowPrice.System E)
    (a : History G (Fin (G ^ 2))) (q : Fin G → Fin (r₄Card J_sym n_coord)) :
    (detTapeFleet (S.tape P a q) S.F_impl S.hs₀).work.err ≤
      (batch G : ℝ) * S.J.mass * (G : ℝ) ^ (-10 : ℤ) := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  letI : NeZero (batch G) := S.hn_kit
  letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
  let u := S.tape P a q
  have hall_le : u.allowance S.F_impl (pairProj (Parts X Z) (batch G)) ≤
      (batch G : ℝ) * S.J.mass * (G : ℝ) ^ (-10 : ℤ) := by
    have ha1 := P.coordTape_allowance_le S.r_kit S.hC_kit_pos.le hz_eq (etaCirc G)
      (heightCirc G) (ellCirc G) S.hN (heightCirc_nonneg G) (ellCirc_nonneg G)
      S.a₀ S.b₀ S.hRp_nn (by positivity) S.hR_s S.hR_a S.hamount_le_G41 a q
    dsimp only at ha1
    have hρ := S.hρ_allow
    dsimp only at hρ
    rw [div_le_iff₀ S.hJ_pos] at hρ
    refine ha1.trans ?_
    calc (batch G : ℝ) * _ ≤ (batch G : ℝ) * ((G : ℝ) ^ (-10 : ℤ) * S.J.mass) :=
          mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg _)
      _ = (batch G : ℝ) * S.J.mass * (G : ℝ) ^ (-10 : ℤ) := by ring
  exact (detTapeFleet_err_le u S.F_impl S.hs₀).trans hall_le
end SubSliceSelection
end JointSetup
end
end Erdos137.FinalPlan
#print axioms Erdos137.FinalPlan.stage_nonneg
#print axioms Erdos137.FinalPlan.JointSetup.var_err
