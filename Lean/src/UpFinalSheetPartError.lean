import UpFinalSheetPartNonneg
import UpFinalSheetPartDeficit
import UpFinalBridgeRun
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
open Erdos137.FinalSheetAssembly Erdos137.FinalPlanSetup Erdos137.FinalOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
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
    {A : Arrangement hζ V U fee D} (o : Option (Whole m k) → ℕ)
    (L : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (P₀ : Joint.Common E) (s₀ : GraphScale (Whole m k) (Whole m k))
    {T : Finset (FinPlace E)} (bill : FinPlace E → ℝ)
    {C ξ ε' err w R : ℝ} {l G g z : ℕ}
    [DecidableEq (Whole m k)] [NeZero (rkCard (Whole m k) (2*N))]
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
local notation "F₀" => actualGroup S P W Q b hm hg hu
local notation "a₀'" => S.a₀ ∘ actualWord S P W Q
local notation "b₀'" => S.b₀ ∘ actualWord S P W Q


theorem actualWorkErr :
    (F₀).work.err ≤ (Fintype.card (J₀) : ℝ) *
      ((batch G : ℝ) * S.J.mass * (G : ℝ) ^ (-10 : ℤ)) := by
  let a := (Q.x_st.basal Q.p_sel Q.i_sel).history
  change (∑ j : J₀, (detTapeFleet (S.tape P a (actualWord S P W Q j))
    S.F_impl S.hs₀).work.err) ≤ _
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => S.var_err P W a (actualWord S P W Q j))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact h

theorem actualError_bound :
    (B₀).deficit F₀ W S.r_kit a₀' b₀' + 0 + (0 + (F₀).work.err) ≤
      (U₀).scale * ((Fintype.card (Whole m k) : ℝ) * ((G : ℝ)+2) * (G : ℝ)^(-10:ℤ)) := by
  rw [add_zero, zero_add]
  refine (add_le_add (actualDeficit S P W Q b hm hg hu) (actualWorkErr S P W Q b hm hg hu)).trans ?_
  rw [actual_scale,Fintype.card_prod,Nat.cast_mul]
  exact le_of_eq (by ring)

private theorem power_estimate {d : ℕ} (hc : d ≤ G) (h : 4 ≤ G) :
    (d:ℝ) * ((G : ℝ)+2) * (G : ℝ)^(-10:ℤ) ≤ (G:ℝ)^(-7:ℤ) := by
  have hG : (4 : ℝ) ≤ G := by exact_mod_cast h
  have hg : (0 : ℝ) < G := by linarith
  have hd : (d:ℝ) ≤ G := by exact_mod_cast hc
  have h₂ : (G:ℝ)+2 ≤ (G:ℝ)^2 := by nlinarith
  calc _ ≤ (G:ℝ) * (G:ℝ)^2 * (G:ℝ)^(-10:ℤ) := by gcongr
       _ = _ := by rw [← pow_succ', ← zpow_natCast, ← zpow_add₀ hg.ne']; norm_num

variable {Y : Type} [Finite Y] [Nonempty Y] {A₁ : Env Y} (U₁ : Test E A₁) (hU : U₁.Pure)
  (i₀ : Fin (G^2+1))
local notation "p₀" => actualAssembly S P W Q b hm hg hu U₁ hU i₀

theorem actualError_nonneg :
    0 ≤ (p₀).ε + (p₀).δ + ((p₀).F.work.join (p₀).Y).err :=
  add_nonneg (add_nonneg (le_max_left ..) le_rfl) (stage_nonneg W _)

variable [IsTotallyComplex E]
theorem actualError_small (hc : Fintype.card (Whole m k) ≤ G) :
    (p₀).ε + (p₀).δ + ((p₀).F.work.join (p₀).Y).err ≤
      (p₀).B.scale * ((G:ℝ)^(-7:ℤ)) :=
  (actualError_bound S P W Q b hm hg hu).trans
    (mul_le_mul_of_nonneg_left (power_estimate hc S.hG4) (U₀).scale_pos.le)

theorem actualError_budget (hc : Fintype.card (Whole m k) ≤ G) :
    (p₀).ε + (p₀).δ + ((p₀).F.work.join (p₀).Y).err ≤
      (p₀).B.scale * ((G:ℝ)^106) := by
  refine (actualError_small S P W Q b hm hg hu U₁ hU i₀ hc).trans ?_
  apply mul_le_mul_of_nonneg_left _ (p₀).B.scale_pos.le
  have hG : (1 : ℝ) ≤ G := by have := S.hG4; exact_mod_cast (by omega : 1 ≤ G)
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ hG (by norm_num)

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.actualError_nonneg
#print axioms Erdos137.FinalPlanSheet.actualError_small
#print axioms Erdos137.FinalPlanSheet.actualError_budget
