import UpOrthoScale
namespace Erdos137.Calibration
open Real Filter
open scoped Classical
noncomputable section

theorem polar_parameters (C : ℝ) (n : ℕ) :
    ∀ᶠ G : ℝ in atTop, (G^2*(n:ℝ) ≤ (2*G)^3) ∧
       (C*exp (G^2) ≤ exp ((2*G)^2)) ∧
       (exp (3*(2*G)^3) ≤ exp (G^4)) ∧
       (exp (-(2*G)^2) ≤ exp (-(G^2))) ∧
       (C ≤ exp ((2*G)^2)) := by
  filter_upwards [eventually_ge_atTop (24:ℝ),eventually_ge_atTop (n:ℝ),
    eventually_ge_atTop C] with G hg hn hc
  have hx : 0 ≤ G := by linarith
  have he : C ≤ exp C := by linarith only [add_one_le_exp C]
  have hh : G ≤ G^2 := by nlinarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hn (sq_nonneg G),pow_nonneg hx 3]
  · refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    nlinarith
  · rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hg (pow_nonneg hx 3)]
  · rw [exp_le_exp]; nlinarith
  · exact he.trans (exp_le_exp.mpr (by nlinarith))

theorem orbit_product_bound {I : Type} [Fintype I] (p : I → ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hc : (Fintype.card I:ℝ) ≤ x^3)
    (hp : ∀ i, (p i:ℝ) ≤ exp (2*x^3)) :
    ((∏ i, p i : ℕ):ℝ) ≤ exp (2*x^6) := by
  rw [Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (p i)) (fun i _ => hp i)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hx 3)]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.polar_parameters
#print axioms Erdos137.Calibration.orbit_product_bound
