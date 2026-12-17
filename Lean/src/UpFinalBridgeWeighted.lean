import UpFinalBridgeNorm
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

local notation "Ω" => Rws Q.p_sel S.u₀

theorem rows_card (hr₄ : r₄ ≤ G) : (Fintype.card (Ω) : ℝ) ≤ exp ((G:ℝ)^2) := by
  have hh : Fintype.card (Ω) ≤ Fintype.card (Fin G → Fin r₄) :=
    Fintype.card_le_of_injective (fun w : Ω => w.val) (fun _ _ h => Subtype.ext h)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh
  have hg : (r₄:ℝ) ≤ exp G :=
    (Nat.cast_le.mpr hr₄).trans (by linarith only [Real.add_one_le_exp G])
  rw [_root_.sq (G:ℝ),Real.exp_nat_mul]
  exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_pow];exact pow_le_pow_left₀ (by positivity) hg G)

theorem weighted_within (hr₄ : r₄ ≤ G) (hb : Real.log (coordArchConst E) ≤ G)
    (x : Ω) (a₀ : History G (Fin (G^2))) (word : (Ω) → Fin G → Fin r₄)
    (y : ∀ w : Ω, S.coordY P a₀ (word w)) (u : Fin (batch G)) :
    Within (RingOfIntegers.basis E) (1 * (G:ℝ)^100)
      (∑ w : Ω, (∏ r ∈ (Finset.univ : Finset (Fin G)).erase Q.p_sel,
        Q.x_st.mat r (x.val r) (w.val r)) * S.coordOut P a₀ (word w) (y w) u) := by
  let v := ∑ w : Ω, (∏ r ∈ (Finset.univ : Finset (Fin G)).erase Q.p_sel,
      Q.x_st.mat r (x.val r) (w.val r)) * S.coordOut P a₀ (word w) (y w) u
  have hG : (4:ℝ) ≤ G := by exact_mod_cast S.hG4
  have hG₁ : (1:ℝ) ≤ G := by linarith only [hG]
  have estimate (τ : E →+* ℂ) : ‖τ (v : E)‖ ≤ exp ((G:ℝ)^2 + (24*(G:ℝ)^4 + 3*(G:ℝ)^42)) := by
    let f := τ.comp (algebraMap (𝓞 E) E)
    change ‖f v‖ ≤ _
    unfold v
    rw [map_sum,Real.exp_add]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (g := fun _ => exp (24*(G:ℝ)^4 + 3*(G:ℝ)^42)) fun w _ => ?_).trans
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (rows_card S P W Q hr₄) (by positivity)
    rw [map_mul,norm_mul,Real.exp_add]
    apply mul_le_mul _ (coord_norm S P a₀ (word w) (y w) u τ) (norm_nonneg _) (Real.exp_pos _).le
    rw [map_prod,norm_prod]
    have hm (r : Fin G) : ‖f (Q.x_st.mat r (x.val r) (w.val r))‖ ≤ S.B_sw :=
      (Q.hx.test r).small _ τ.toRatAlgHom _
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hm i)).trans ?_
    rw [Finset.prod_const]
    have hcard : ((Finset.univ : Finset (Fin G)).erase Q.p_sel).card ≤ G :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    refine (pow_le_pow_right₀ S.hB_sw_ge1 hcard).trans_eq ?_
    unfold JointSetup.B_sw
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hw := (within_of_norm_bound (K:=E)).choose_spec.2 v _ estimate
  have h₁ : (G:ℝ) ≤ (G:ℝ)^42 := by simpa using pow_le_pow_right₀ hG₁ (by decide : 1 ≤ 42)
  have h₂ := pow_le_pow_right₀ hG₁ (by decide : 2 ≤ 42)
  have h₃ := pow_le_pow_right₀ hG₁ (by decide : 4 ≤ 42)
  have h₄ := pow_le_pow_right₀ hG₁ (by decide : 45 ≤ 100)
  have h₅ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hG 3)
    (by positivity : 0 ≤ (G:ℝ)^42)
  intro i
  apply (hw i).trans
  apply Real.exp_le_exp.mpr
  change Real.log (coordArchConst E) + _ ≤ _
  nlinarith only [hb,h₁,h₂,h₃,h₄,h₅,show (0:ℝ) ≤ (G:ℝ)^42 by positivity]

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.rows_card
#print axioms Erdos137.FinalPlanSheet.weighted_within
