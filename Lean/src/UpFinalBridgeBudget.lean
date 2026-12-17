import UpFinalBridgeWeighted
import UpFinalBridgeStages
import UpFinalSheetPartError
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

structure BudgetSize (E J : Type) [Field E] [NumberField E] [Fintype J] (n G : ℕ) : Prop where
  letters : r₄Card J n ≤ G
  field : Real.log (coordArchConst E) ≤ G
  symbols : Fintype.card J ≤ G
  cost : 1 + 6 * (rkCard J n:ℝ) * Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) *
    (log 3 + 1) ≤ 1 * (G:ℝ)^4

theorem budget_limit (E J : Type) [Field E] [NumberField E] [Fintype J] (n : ℕ) :
    ∀ᶠ G : ℕ in atTop, BudgetSize E J n G := by
  let c := 1 + 6 * (rkCard J n:ℝ) * Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) *
    (log 3 + 1)
  filter_upwards [eventually_ge_atTop (r₄Card J n),eventually_ge_atTop (Fintype.card J),
    eventually_ge_atTop (1:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (log (coordArchConst E))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with G h₁ h₂ h₃ h₄ h₅
  refine ⟨h₁,h₄,h₂,?_⟩
  have hG : (1:ℝ) ≤ G := by exact_mod_cast h₃
  exact le_trans h₅ (by simpa using pow_le_pow_right₀ hG (by decide : 1 ≤ 4))

theorem bound_board (size : BudgetSize E (Whole m k) (2*N) G)
    (j : Z₀) (x : (run₁).p.signals.S) (c : Γ₀) :
    Within (RingOfIntegers.basis E) (1 * (G:ℝ)^100) (boardValues (run₁).B j x c) := by
  have hs (c' : Side₀) : Within (RingOfIntegers.basis E) (1 * (G:ℝ)^100)
      (boardValues (run₁).B j x (sideCol c')) := by
    rw [board_side]
    exact weighted_within S P W Q size.letters size.field j.2 ah
      (fun w => sideWord S P W Q (w,c')) (fun w => x.2 (w,c')) j.1
  rcases c with (c|c)|c
  · rw [board_live]
    exact weighted_within S P W Q size.letters size.field j.2 ah
      (fun w => actualWord S P W Q (w,c)) (fun w => x.1 (w,c)) j.1
  · exact hs (.inl c)
  · exact hs (.inr c)

theorem bound_res (size : BudgetSize E (Whole m k) (2*N) G)
    (j : Z₀) (y : Q.Y_res) (c : Γ₀) :
    Within (RingOfIntegers.basis E) (1 * (G:ℝ)^100) (Q.res_z j y c) := by
  rcases j with ⟨u',g'⟩
  rw [Q.hres_z_eq]
  exact weighted_within S P W Q size.letters size.field g'
    (Q.x_st.basal Q.p_sel Q.s₀).history
    (fun w => twinIndex Q.p_sel S.u₀ (w,.inl (Fin.natAdd rk (e.symm c))))
    (fun w => cast Q.hY_res_eq y (w,e.symm c)) u'

theorem budget_one (size : BudgetSize E (Whole m k) (2*N) G) :
    Nonempty ((run₁).Budget 1) :=
  concrete_budget S P W Q b hm hg hu pace i₀
    (actualError_nonneg S P W Q b hm hg hu U₁ (sideTest_pure S P W Q i₀) i₀)
    (actualError_budget S P W Q b hm hg hu U₁ (sideTest_pure S P W Q i₀) i₀ size.symbols)
    (RingOfIntegers.basis E) zero_le_one
    (bound_board S P W Q b hm hg hu pace i₀ size) (bound_res S P W Q size) size.cost
end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.budget_limit
#print axioms Erdos137.FinalPlanSheet.budget_one
