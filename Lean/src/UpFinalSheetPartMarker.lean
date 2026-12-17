import UpFinalSheetPartCeiling
import UpFinalSheetPartBlank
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
open Erdos137.FinalSheetAssembly.MarkSum

def feeBlank (u : Fin NN) (x : {j // u < j} → ℝ) :=
  let c := rowCap S.B (c:=S.feeCeil u x)
  G * c + c

theorem feeBlank_nn (u : Fin NN) (x : {j // u < j} → ℝ) :
    0 ≤ S.feeBlank u x := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  have h := rowCap_nn S.B (S.feeCeil_nn u x)
  unfold feeBlank
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg G) h) h

variable (P : GridPassEnv S.B)
    {r : Fin G} {a : History G (Fin (G^2))} (hf : Filled r.val a) (z i : Fin (G^2))
    (q : Fin G → Fin (r₄Card J_sym n_coord))
    (hblank : symOf S.B.e_rk (q r) = 0)
    {Y : Type} [Finite Y] [Nonempty Y] {N : Env Y}
    {π₀ : Y → S.coordY P (Function.update a r (some i)) q}
    (hπ : N.Local (S.coordEnv P (Function.update a r (some i)) q) π₀)
local notation "a'" => Function.update a r (some i)
local notation "u₀" => S.tape P a' q
local notation "w₀" => (detTapeFleet (u₀) S.F_impl S.hs₀).work
local notation "i₀" => ix (r,z)

include hf hblank in
theorem marker_ceiling :
    ((coordMarkerTest (u₀) S.F_impl S.hs₀).pull hπ).fee ≤
      S.feeBlank i₀ (fun j => P.x_pos j.1) := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  unfold coordMarkerTest
  rw [map_add, map_add, (test_pull_taps hπ _ (w₀).taps).fee, add_zero]
  let h := (w₀).loc.comp hπ
  rw [test_pull_pull]
  let d := coordSeq P.jointPasses a' q
  letI : IsEmpty (S.init₀ q).U := inferInstanceAs (IsEmpty Empty)
  let f := fun (yu : Parts X Z × Fin (batch G)) (σ : Gal(E/ℚ)) (D : Band) =>
    ((Prior.mark (((u₀).typed yu).post (fun y => σ • y)) D S.B.t_top).pull h).fee
  have he : ((u₀).marks.pull h).fee = MarkSum.value f d := by
    refine (congrArg (fun t => (Test.pull h t).fee) (archive_of_empty (S.init₀ q) d)).trans ?_
    unfold MarkSum.value
    erw [map_sum,map_sum]
    rfl
  refine he.trans_le ?_
  have hq : P.jointPasses r i (q r) = P.jointPasses r z (q r) :=
    P.jointPasses_blank_eq r i z hblank
  have hd : d = coordSeq P.jointPasses (Function.update a r (some z)) q := by
    unfold d
    rw [coordSeq_update _ hf, coordSeq_update _ hf, hq]
  rw [hd]
  refine blankCap S.B P f hf z q (S.feeCeil_nn i₀ (fun j => P.x_pos j.1)) hblank ?_
  intro yu σ b
  let ht := (((u₀).typed yu).post (fun y => σ • y)).comp h
  exact S.fee_one P a' q yu σ ((w₀).proj ∘ π₀) (S.hf_sec_mass yu.1)
    ht i₀ (fun j => P.x_pos j.1) b S.B.t_top

include hf hblank in
theorem full_ceiling (m₀ : ℕ) :
    ((coordFullTest (u₀) S.F_impl S.hs₀ S.top m₀).pull hπ).fee ≤
      S.feeBlank i₀ (fun j => P.x_pos j.1) := by
  have ht : (coordModTest (u₀) S.F_impl S.hs₀ S.top m₀).Taps :=
    test_taps_sum univ _ (fun _ _ => Test.all_tap _ _ _)
  rw [coordFullTest,map_add,map_add,(test_pull_taps hπ _ ht).fee,add_zero]
  exact S.marker_ceiling P hf z i q hblank hπ

end SubSliceSelection
end JointSetup
end
end Erdos137.FinalPlan
#print axioms Erdos137.FinalPlan.JointSetup.full_ceiling
