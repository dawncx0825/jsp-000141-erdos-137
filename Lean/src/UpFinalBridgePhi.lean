import UpFinalBridgeLanes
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


local notation "U₁" => sideTest S P W Q i₀
local notation "p₁" => actualAssembly S P W Q b hm hg hu U₁ (sideTest_pure S P W Q i₀) i₀


local notation "Ω" => Rws Q.p_sel S.u₀
local notation "Y" => Q.Y_main × Q.Y_res

local notation "F₁" => currentSplit S P W Q

theorem eval_half {K Y' : Type} [Field K] {n G : ℕ}
    (p : Fin G) (u : Fin (n+n)) (M : Fin G → Matrix (Fin (n+n)) (Fin (n+n)) (𝓞 K))
    (d : OtherWords (m:=fun _ : Fin G => n+n) p u)
    (f : (OtherWords (m:=fun _ : Fin G => n+n) p u × Fin n → 𝓞 K) →ₗ[𝓞 K] (Y' → 𝓞 K))
    (v : Fin n → 𝓞 K) (y : Y') :
    f (halfCoeffs p u M d v) y =
      ∑ i : Fin n, v i * ∑ w : OtherWords (m:=fun _ : Fin G => n+n) p u,
        (∏ r ∈ (Finset.univ : Finset (Fin G)).erase p, M r (d.val r) (w.val r)) *
        f (Pi.single (w,i) 1) y := by
  let x := halfCoeffs p u M d v
  have he : (∑ i, x i • Pi.single i (1:𝓞 K)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  have h := congrArg (fun z => f z y) he.symm
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  refine h.trans ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => mul_assoc _ _ _

def actualProgram (e' : Fin rk ≃ (Γ₀)) (hot : Bool) (L' : Matrix (Γ₀) (Γ₀) (𝓞 E)) :=
  stageRunProgram (run₁) (board_typed S P W Q b hm hg hu pace i₀) Q.res_z_typed e' e e hot L'

local notation "prog" => actualProgram S P W Q b hm hg hu pace i₀

theorem program_aligned (e' : Fin rk ≃ (Γ₀)) (hot : Bool) (L' : Matrix (Γ₀) (Γ₀) (𝓞 E)) :
    Aligned ((prog) e' hot L') e' e e hot L'
      (run₁).d (run₁).B.c (boardValues (run₁).B) (run₁).z :=
  stageRunProgram_aligned (run₁) (board_typed S P W Q b hm hg hu pace i₀)
    Q.res_z_typed e' e e hot L'

theorem program_phi (e' : Fin rk ≃ (Γ₀)) (hot : Bool) (L' : Matrix (Γ₀) (Γ₀) (𝓞 E))
    (j : Z₀) (v : Fin r₂ → 𝓞 E) (y : Y) :
    (F₁).f j.1 (halfCoeffs Q.p_sel S.u₀ Q.x_st.mat j.2 v) y =
      ((prog) e' hot L').Φ j v (mainEquiv S P W Q y.1,y.2) := by
  refine Eq.trans (eval_half _ _ _ _ _ _ _) ?_
  refine Eq.trans ?_ ((program_aligned S P W Q b hm hg hu pace i₀ e' hot L').eval j v
    (mainEquiv S P W Q y.1,y.2)).symm
  refine Finset.sum_congr rfl fun d _ => congrArg (v d * ·) ?_
  obtain ⟨d,rfl⟩ := (finSumFinEquiv (m:=rk) (n:=rk)).surjective d
  simp only [joinLetters,Function.comp_apply,Equiv.symm_apply_apply]
  cases d with
  | inl d => exact main_active S P W Q b hm hg hu pace i₀ j y d
  | inr d => exact rear_active S P W Q j y d

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.program_aligned
#print axioms Erdos137.FinalPlanSheet.program_phi
