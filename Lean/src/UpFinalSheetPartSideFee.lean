import UpFinalSheetPartMarker
import UpFinalBridgeSide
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
local notation "fc" => fillerCount A S.B.a_yg
local notation "ix" => Erdos137.Calibration.Edge.candidate G (G^2) fc
local notation "r₀" => ix (Q.p_sel,Q.i_sel)
local notation "x₀" => fun j : {j // r₀ < j} => P.x_pos j.1
local notation "rows" => Rws Q.p_sel S.u₀
open Erdos137.FinalSheetAssembly.MarkSum

theorem side_blank (j : Ix₀) :
    symOf S.B.e_rk (sideWord S P W Q j Q.p_sel) = 0 := by
  let u := e.symm (sideCol j.2)
  change symOf S.B.e_rk (plainWords (m := fun _ : Fin G => r₄) Q.p_sel S.u₀
    (j.1, (u.castAdd rk).castAdd r₂) Q.p_sel) = 0
  rw [plain_at,S.hB_e]
  have he : e u = sideCol j.2 := e.apply_symm_apply _
  unfold symOf
  have h1 :
      (finSumFinEquiv (m := r₂) (n := r₂)).symm
        ((u.castAdd (rk)).castAdd (r₂)) =
        .inl (u.castAdd (rk)) := by
    change (finSumFinEquiv.symm (finSumFinEquiv (.inl _))) = _
    rw [Equiv.symm_apply_apply]
  have h2 :
      (finSumFinEquiv (m := rk) (n := rk)).symm
        (u.castAdd (rk)) = .inl u := by
    change (finSumFinEquiv.symm (finSumFinEquiv (.inl u))) = _
    rw [Equiv.symm_apply_apply]
  rw [h1]
  dsimp only
  rw [h2]
  dsimp only
  rw [he]
  cases j.2 <;> rfl

theorem sideFee (i₀ : Fin (G^2+1)) :
    (sideTest S P W Q i₀).fee ≤ (Fintype.card (Ix₀):ℝ) * S.feeBlank r₀ x₀ := by
  unfold sideTest Erdos137.FinalPlan.testPi
  rw [map_sum]
  refine sumCap (S.feeBlank_nn _ _) le_rfl (fun j => ?_)
  exact S.full_ceiling P (r:=Q.p_sel) (a:=Q.x_st.history) Q.hx.used Q.i_sel Q.i_sel
    (sideWord S P W Q j) (side_blank S P W Q j)
    (Erdos137.FinalPlan.localPi (fun j' : Ix₀ => S.coordEnv P ah (sideWord S P W Q j')) j) (S.k_sel i₀)

theorem resFee :
    Q.res_base.fee ≤ (Fintype.card ((rows) × Fin rk):ℝ) * S.feeBlank r₀ x₀ := by
  rw [Q.hres_base_eq]
  unfold Erdos137.FinalPlan.testPi
  rw [map_sum,map_sum]
  refine sumCap (S.feeBlank_nn _ _) le_rfl (fun j => ?_)
  let q := fun d : (rows) × Fin rk => twinIndex Q.p_sel S.u₀
    (d.1,.inl (Fin.natAdd rk d.2))
  have hq : symOf S.B.e_rk (q j Q.p_sel) = 0 := by
    change symOf S.B.e_rk (plainWords (m:=fun _ : Fin G => r₄) Q.p_sel S.u₀
      (j.1,(Fin.natAdd rk j.2).castAdd r₂) Q.p_sel) = 0
    rw [plain_at]
    exact symOf_piece3 S.B.e_rk j.2
  rw [test_pull_pull]
  let loc := (Erdos137.FinalPlan.localPi (fun j' : (rows) × Fin rk =>
    S.coordEnv P (Q.x_st.basal Q.p_sel Q.s₀).history (q j')) j).comp Q.hA_res_iso.local
  exact S.marker_ceiling P (r:=Q.p_sel) (a:=Q.x_st.history) Q.hx.used Q.i_sel Q.s₀
    (q j) hq loc

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.sideFee
#print axioms Erdos137.FinalPlanSheet.resFee
