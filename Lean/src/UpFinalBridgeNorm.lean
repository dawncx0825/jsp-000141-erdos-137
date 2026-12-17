import UpFinalBridgeBoard
import UpFinalJointVary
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

attribute [local instance] Erdos137.Calibration.pageFintype

theorem credit_total (a₀ : History G (Fin (G^2))) (word : Fin G → Fin r₄) :
    (∑ r, (S.Cf P).credit a₀ r (word r)) ≤ (G:ℝ)^42 := by
  let A₀ := (S.N_menu : ℝ) * (((G^2:ℕ):ℝ) * (Fintype.card Gal(E/ℚ):ℝ) * meshMaxVol A +
    (Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ):ℝ) * S.R_p)
  have ha : ∀ r, (S.Cf P).credit a₀ r (word r) ≤ A₀ := fun r =>
    ((S.Cf P).credit_cap _ _ _).trans
      (maxCredit_markedFill_le P S.D₀_res S.r_menu S.hr_menu
        (S.hR_s (Fin.last (Fintype.card (Whole m k)))) r)
  refine (Finset.sum_le_sum (s:=univ) fun r _ => ha r).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hA : 0 ≤ A₀ := by
    dsimp only [A₀]
    have := S.hRp_nn
    have := meshMaxVol_nonneg A
    positivity
  let d := (Module.finrank ℚ E:ℝ)
  let z' := d * |Real.log (S.D_sw ⟨0,by have := S.hG4; omega⟩)| + (r₄:ℝ) * A₀
  have hz' : A₀ ≤ z' :=
    (le_mul_of_one_le_left hA (by exact_mod_cast
      (neZero_r₄Card (J_sym:=Whole m k) (n_coord:=2*N)).pos : (1:ℝ) ≤ r₄)).trans
      (le_add_of_nonneg_left (by unfold d; positivity))
  have h₀ : 0 ≤ z' := hA.trans hz'
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hD : 0 ≤ S.D₀_res := S.hD₀_pos.le
  have hprice : d * ((G:ℝ)^41 + (G:ℝ)^40) +
      G * (z' + (r₄:ℝ)*d*S.D₀_res + (r₄:ℝ)*z') ≤ (G:ℝ)^42 := S.hprice_aux
  exact (mul_le_mul_of_nonneg_left
    (hz'.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ (r₄:ℝ)*d*S.D₀_res)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ (r₄:ℝ)*z')))) (Nat.cast_nonneg G)).trans
    ((le_add_of_nonneg_left (by positivity)).trans hprice)

theorem coord_norm (a₀ : History G (Fin (G^2))) (word : Fin G → Fin r₄)
    (y : S.coordY P a₀ word) (u : Fin (batch G)) (τ : E →+* ℂ) :
    ‖τ (S.coordOut P a₀ word y u : E)‖ ≤ exp (3 * (G:ℝ)^42) := by
  letI := S.hn_kit
  letI := neZero_r₄Card (J_sym:=Whole m k) (n_coord:=2*N)
  letI := parts_nonempty X Z
  let raw := S.mkRawPacketShift P (fun _ : PUnit.{1} => 0) (fun _ => by omega) a₀
  have hsmall := raw.small u τ word y
  let d := (Module.finrank ℚ E:ℝ)
  have hd : 1 ≤ d := by dsimp only [d]; exact_mod_cast (show 1 ≤ Module.finrank ℚ E from Module.finrank_pos (R:=ℚ) (M:=E))
  have hd' : 0 < d := by linarith only [hd]
  have hG : 1 ≤ (G:ℝ) := by have := S.hG4;exact_mod_cast (by omega : 1 ≤ G)
  have h₀ : S.Δ₀_shift / d ≤ (G:ℝ)^42 :=
    (div_le_self (pow_nonneg (Real.log_nonneg hG) _) hd).trans
      ((pow_le_pow_left₀ (Real.log_nonneg hG) (Real.log_le_self (by positivity)) 13).trans
        (pow_le_pow_right₀ hG (by decide)))
  have hcredit : (∑ r, (S.Cf P).credit a₀ r (word r)) / d ≤ (G:ℝ)^42 :=
    (div_le_iff₀ hd').mpr ((credit_total S P a₀ word).trans
      (le_mul_of_one_le_right (by positivity) hd))
  have hW : S.W_0 ≤ (G:ℝ)^42 := S.hW₀_hi.trans (pow_le_pow_right₀ hG (by decide))
  have hw : ∑ r, (S.Cf P).weight τ r (word r) ≤ 0 :=
    Finset.sum_nonpos fun r _ => (discount_bounds rk S.hD₀_pos.le _).2
  have hsize : (S.Cf P).r τ * ∏ r, (S.Cf P).scale a₀ τ r (word r) =
      exp (S.W_0 + ((∑ r, (S.Cf P).weight τ r (word r)) +
        (∑ r, (S.Cf P).credit a₀ r (word r)) / d)) := by
    unfold Menu.scale
    rw [← Real.exp_sum,Finset.sum_add_distrib,← Finset.sum_div,Real.exp_add S.W_0]
    rfl
  refine hsmall.trans ?_
  change exp (S.Δ₀_shift / d) * ((S.Cf P).r τ * ∏ r, (S.Cf P).scale a₀ τ r (word r)) / 2 ≤ _
  rw [hsize,← Real.exp_add]
  exact (div_le_self (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 2)).trans
    (Real.exp_le_exp.mpr (by linarith only [h₀,hcredit,hW,hw]))

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.credit_total
#print axioms Erdos137.FinalPlanSheet.coord_norm
