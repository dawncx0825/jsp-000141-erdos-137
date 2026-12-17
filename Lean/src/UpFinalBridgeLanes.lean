import UpFinalBridgeRead
import UpFinalDirectIso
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


local notation "Ω" => Rws Q.p_sel S.u₀
local notation "Y" => Q.Y_main × Q.Y_res

def currentSplit :
    Split E (Fin (G^2+1)) (Q.A_main.prod Q.A_res) Q.A_blank (batch G) Q.p_sel S.u₀ :=
  letI := Q.inst_r₂
  letI := Q.inst_r₄
  letI := Q.inst_b
  (Q.V₁ Q.i_sel).split S.hΔ₀_nn

local notation "F₁" => currentSplit S P W Q

theorem current_scale : (F₁).scale = (run₁).p.signals.scale := by
  change (batch G:ℝ) * S.J.mass * (Fintype.card (Ω):ℝ) =
    (Fintype.card (Ω):ℝ) * (batch G:ℝ) * S.J.mass
  ring

theorem current_cut (j : Z₀) : (F₁).c j.1 = (run₁).B.c j := rfl

theorem live_active (j : Z₀) (y : Y) (c : Whole m k) :
    (∑ w : Ω,
      (∏ r ∈ (Finset.univ : Finset (Fin G)).erase Q.p_sel, Q.x_st.mat r (j.2.val r) (w.val r)) *
      (F₁).f j.1 (Pi.single (w,(e.symm (.inl (.inl c))).castAdd rk) 1) y) =
      boardValues (run₁).B j (mainEquiv S P W Q y.1) (.inl (.inl c)) := by
  refine Eq.trans ?_ (board_live S P W Q b hm hg hu pace i₀ (mainEquiv S P W Q y.1) j c).symm
  refine Finset.sum_congr rfl fun w _ => ?_
  have he : e.symm (.inl (.inl c)) = S.B.e_rk.symm (.inl (.inl c)) :=
    congrArg (fun e₀ : Fin rk ≃ (Γ₀) => e₀.symm (.inl (.inl c))) S.hB_e.symm
  rw [he]
  exact congrArg (_ * ·) (Q.hV₁_active_main Q.i_sel j.1 w
    (S.B.e_rk.symm (.inl (.inl c))) y.1 y.2)

theorem side_active (j : Z₀) (y : Y) (c : Side₀) :
    (∑ w : Ω,
      (∏ r ∈ (Finset.univ : Finset (Fin G)).erase Q.p_sel, Q.x_st.mat r (j.2.val r) (w.val r)) *
      (F₁).f j.1 (Pi.single (w,(e.symm (sideCol c)).castAdd rk) 1) y) =
      boardValues (run₁).B j (mainEquiv S P W Q y.1) (sideCol c) := by
  refine Eq.trans ?_ (board_side S P W Q b hm hg hu pace i₀ (mainEquiv S P W Q y.1) j c).symm
  unfold sideMix
  refine Finset.sum_congr rfl fun w _ => ?_
  exact congrArg (_ * ·) (Q.hV₁_active_main Q.i_sel j.1 w
    (e.symm (sideCol c)) y.1 y.2)

theorem main_active (j : Z₀) (y : Y) (d : Fin rk) :
    (∑ w : Ω,
      (∏ r ∈ (Finset.univ : Finset (Fin G)).erase Q.p_sel, Q.x_st.mat r (j.2.val r) (w.val r)) *
      (F₁).f j.1 (Pi.single (w,d.castAdd rk) 1) y) =
      boardValues (run₁).B j (mainEquiv S P W Q y.1) (e d) := by
  obtain ⟨c,rfl⟩ := e.symm.surjective d
  rw [e.apply_symm_apply]
  rcases c with (c|c)|c
  · exact live_active S P W Q b hm hg hu pace i₀ j y c
  · exact side_active S P W Q b hm hg hu pace i₀ j y (.inl c)
  · exact side_active S P W Q b hm hg hu pace i₀ j y (.inr c)

theorem rear_active (j : Z₀) (y : Y) (d : Fin rk) :
    (∑ w : Ω,
      (∏ r ∈ (Finset.univ : Finset (Fin G)).erase Q.p_sel, Q.x_st.mat r (j.2.val r) (w.val r)) *
      (F₁).f j.1 (Pi.single (w,Fin.natAdd rk d) 1) y) =
      Q.res_z j y.2 (e d) := by
  rcases j with ⟨u',g'⟩
  rw [Q.hres_z_eq,e.symm_apply_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact congrArg (_ * ·) (Q.hV₁_active_res Q.i_sel u' w d y.1 y.2)
end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.main_active
#print axioms Erdos137.FinalPlanSheet.rear_active
#print axioms Erdos137.FinalPlanSheet.current_scale
