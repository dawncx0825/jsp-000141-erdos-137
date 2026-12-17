import UpFinalDirectMain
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
local notation "Main₀" => Rws Q.p_sel S.u₀ × Fin rk
local notation "lsplit" => liveIndex (W:=Rws Q.p_sel S.u₀) S.B.e_rk e S.hB_e

abbrev mainWord (j : Main₀) :=
  twinIndex Q.p_sel S.u₀ (j.1,.inl (j.2.castAdd rk))

abbrev curY (j : Main₀) := S.coordY P ah (mainWord S P W Q j)
abbrev curA (j : Main₀) := S.coordEnv P ah (mainWord S P W Q j)

abbrev liveY (j : J₀) := S.coordY P ah (actualWord S P W Q j)
abbrev liveA (j : J₀) := S.coordEnv P ah (actualWord S P W Q j)

def mainEquiv : Q.Y_main ≃ ((∀ j : J₀, liveY S P W Q j) × sideSpace S P W Q) :=
  ((Equiv.cast Q.hY_main_eq).trans
    (Equiv.piCongrRight fun j => (Q.hmain_same Q.i_sel j).equivY S.F_impl S.hs₀)).trans
    (mainSeparate (curY S P W Q) lsplit)

theorem mainIso :
    Q.A_main.IsIso ((Env.pi (liveA S P W Q)).prod (sideEnv S P W Q)) (mainEquiv S P W Q) :=
  (Q.hA_main_iso.trans (isIso_piCongrRight _ fun j =>
    ((Q.hmain_same Q.i_sel j).spec S.F_impl S.hs₀).1)).trans (separate_iso (curA S P W Q) lsplit)

def liveTest (i₀ : Fin (G^2+1)) : Test E (Env.pi (liveA S P W Q)) :=
  Erdos137.FinalPlan.testPi fun j : J₀ =>
    coordFullTest (S.tape P ah (actualWord S P W Q j)) S.F_impl S.hs₀ S.top (S.k_sel i₀)

theorem separate_tests {K α β γ : Type} [Field K] [NumberField K] [Fintype α] [Fintype β] [Fintype γ]
    {D : γ → Type} [∀ i, Finite (D i)] (A : ∀ i, Env (D i)) (e : α ⊕ β ≃ γ) (t : ∀ i, Test K (A i)) :
    Erdos137.FinalPlan.testPi t =
      (pairedTest (Erdos137.FinalPlan.testPi fun i => t (e (.inl i)))
        (Erdos137.FinalPlan.testPi fun i => t (e (.inr i)))).pull (separate_iso A e).local := by
  unfold pairedTest Erdos137.FinalPlan.testPi
  simp only [map_add, map_sum]
  rw [← Equiv.sum_comp e (fun i => (t i).pull (Erdos137.FinalPlan.localPi A i)), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  all_goals
    simp only [test_pull_pull]
    rfl

theorem main_tests (i₀ : Fin (G^2+1)) :
    Q.S_main Q.i_sel i₀ =
      (pairedTest (liveTest S P W Q i₀) (sideTest S P W Q i₀)).pull (mainIso S P W Q).local := by
  let t := fun j : Main₀ => coordFullTest (S.tape P ah (mainWord S P W Q j)) S.F_impl S.hs₀ S.top (S.k_sel i₀)
  let eM := fun j : Main₀ => (Q.hmain_same Q.i_sel j).equivY S.F_impl S.hs₀
  let hM := fun j : Main₀ => ((Q.hmain_same Q.i_sel j).spec S.F_impl S.hs₀).1
  rw [Q.hS_main_eq]
  refine (congrArg (fun y => Test.pull Q.hA_main_iso.local y) (congr_testPi eM hM t)).trans ?_
  rw [separate_tests (curA S P W Q) lsplit t, test_pull_pull, test_pull_pull]
  rfl

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.mainIso
#print axioms Erdos137.FinalPlanSheet.main_tests
