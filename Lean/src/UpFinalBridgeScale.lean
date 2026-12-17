import UpFinalBridgeMean

namespace Erdos137.FinalPlanSheet
open Real NumberField Finset Filter
open Erdos137.Up Erdos137.FinalPlan Erdos137.Price Erdos137.Relative
open Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem portion_large {x t y : ℝ} (hx : 4 ≤ x) (ht : 0 ≤ t) (htx : 2 ≤ t*x)
    (hy : x^39 ≤ y) : 32 * x^2 ≤ t*y := by
  have h₁ : x^4 ≤ x^38 := pow_le_pow_right₀ (by linarith) (by decide)
  have h₂ : 16 ≤ x^2 := by nlinarith
  have h₃ : 16*x^2 ≤ x^4 := by nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg x)]
  have h₄ := mul_le_mul_of_nonneg_right htx (by positivity : 0 ≤ x^38)
  nlinarith only [h₁,h₃,h₄,mul_le_mul_of_nonneg_left hy ht]

theorem slack_portion {x t : ℝ} (hx : 4 ≤ x) (htx : 2 ≤ t*x) :
    2*x^(-2:ℤ) ≤ t*x^(-1:ℤ) := by
  have h : 0 < x := by linarith
  rw [show (-2:ℤ) = -(2:ℕ) by norm_num, zpow_neg, zpow_natCast, zpow_neg_one]
  field_simp
  simpa only [mul_comm] using htx

theorem control_exp {x b c r d t y : ℝ} {n : ℕ}
    (hx : 4 ≤ x) (hb : 0 ≤ b) (hb' : b ≤ x) (hc : c ≤ x)
    (hr : r ≤ x) (hd : -x ≤ d) (hn : (n:ℝ) ≤ x+1)
    (ht : 0 ≤ t) (htx : 2 ≤ t*x) (hy : x^39 ≤ y) :
    (1+x^2) * (x * ((n:ℝ) * (exp (r+max 0 c))^n * (exp r*b)))^2 ≤
      x^(-2:ℤ) * exp (t*y+d+x^(-2:ℤ))^2 := by
  have hxp : 0 < x := by linarith
  have h₀ : (n:ℝ) ≤ exp x := hn.trans (Real.add_one_le_exp _)
  have h₁ : x ≤ exp x := by linarith only [Real.add_one_le_exp x]
  have h₂ : 1+x^2 ≤ exp (x^2) := by linarith only [Real.add_one_le_exp (x^2)]
  have h₃ : (exp (r+max 0 c))^n ≤ exp ((x+1)*(2*x)) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by linarith only [hr,max_le hxp.le hc]) (Nat.cast_nonneg n) |>.trans
      (mul_le_mul_of_nonneg_right hn (by positivity))
  have h₄ : x * ((n:ℝ) * (exp (r+max 0 c))^n * (exp r*b)) ≤
      exp x * (exp x * exp ((x+1)*(2*x)) * (exp x * exp x)) := by
    have hb'' := hb'.trans h₁
    exact mul_le_mul h₁ (mul_le_mul (mul_le_mul h₀ h₃ (by positivity) (by positivity))
      (mul_le_mul (Real.exp_le_exp.mpr hr) hb'' hb (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [show (-2:ℤ) = -(2:ℕ) by norm_num,zpow_neg,zpow_natCast,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  apply (mul_le_mul (mul_le_mul h₂ (pow_le_pow_left₀ (by positivity) h₄ 2) (by positivity) (by positivity))
    (pow_le_pow_left₀ hxp.le h₁ 2) (by positivity) (by positivity)).trans
  simp only [← Real.exp_add,← Real.exp_nat_mul, Real.exp_le_exp]
  norm_num
  have h₅ := portion_large hx ht htx hy
  nlinarith only [h₅,hd,hx,show 0 ≤ (x^2)⁻¹ by positivity]

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {J : Type} [Fintype J] {V U : J → Actual E} {fee : J → ℝ}
    {D : ∀ j, LeafData hζ t X Z (V j) (fee j)}
    (A : Arrangement hζ V U fee D)

structure Numeric (G : ℕ) : Prop where
  basis : basisSumSup E ≤ G
  sphere : -(G:ℝ) ≤ Width.sphereTerm E
  mesh : meshMaxVol A ≤ G
  large : ∀ y : Parts X Z, 2 ≤ portion y * G
  small : ∀ y : Parts X Z, portion y ≤ G
  center : ∀ (j : J) (y : Parts X Z), |Up.offset hζ V fee D 0 (fun _ => 0) j y| ≤ G

theorem numeric_limit : ∀ᶠ G : ℕ in atTop, Numeric A G := by
  have h : ∀ x : ℝ, ∀ᶠ G : ℕ in atTop, x ≤ (G:ℝ) := fun x =>
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  have h₁ : ∀ᶠ G : ℕ in atTop, ∀ y : Parts X Z, 2 ≤ portion y * G := by
    apply Filter.eventually_all.mpr
    intro y
    filter_upwards [h (2/portion y)] with G hG
    exact (div_le_iff₀' (portion_pos y)).mp hG
  have h₂ : ∀ᶠ G : ℕ in atTop, ∀ y : Parts X Z, portion y ≤ G :=
    Filter.eventually_all.mpr fun y => h (portion y)
  have h₃ : ∀ᶠ G : ℕ in atTop, ∀ (j : J) (y : Parts X Z),
      |Up.offset hζ V fee D 0 (fun _ => 0) j y| ≤ G :=
    Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun y => h _
  filter_upwards [h (basisSumSup E),h (-Width.sphereTerm E),h (meshMaxVol A),h₁,h₂,h₃]
    with G hb hs hm hl hu hc
  exact ⟨hb,neg_le.mp hs,hm,hl,hu,hc⟩

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.control_exp
#print axioms Erdos137.FinalPlanSheet.numeric_limit
