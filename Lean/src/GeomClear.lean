import GeomSpecialize
import OAI.NumberTheory.Beal.Gauss.Descent

/-! Uniform control of partial sums of coefficients of a tensor power.
The clearing scalar has the form D^n with D independent of the power,
the fiber, and the selected subset of exponents. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Tensor
open Gauss Finset Real
open scoped Classical BigOperators
noncomputable section

variable {ν A X ι : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
  [Fintype X] [Fintype ι]

theorem clear_base (P : ι → X → MvPolynomial ν A) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ j x, MvPolynomial.C (d:A)*P j x ∈ intPoly ν A := by
  let S := univ.biUnion fun j : ι => univ.biUnion fun x : X =>
    (P j x).support.image (P j x).coeff
  let : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  let : Algebra.IsAlgebraic ℤ A := Algebra.IsAlgebraic.trans ℤ ℚ A
  obtain ⟨d,hd,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ S
  refine ⟨d,hd,fun j x => ?_⟩
  rw [(P j x).as_sum,mul_sum]
  refine (intPoly ν A).sum_mem fun e he => ?_
  have h' : IsIntegral ℤ ((d:A) * (P j x).coeff e) := by
    rw [← zsmul_eq_mul]
    exact h _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr
      ⟨x,mem_univ _,mem_image_of_mem _ he⟩⟩)
  rw [MvPolynomial.monomial_eq,← mul_assoc,← map_mul]
  exact (intPoly ν A).mul_mem (intPoly_C h') ((intPoly ν A).prod_mem fun k _ =>
    (intPoly ν A).pow_mem (intPoly_X k) _)

theorem base_arch (Q : X → MvPolynomial ν A) :
    ∃ R : ℝ, PolyArch (algebraMap ℚ A) Q (fun _ _ => 0) (fun _ => R) := by
  choose M hM using fun x => exists_arch (algebraMap ℚ A)
    (fun d : (Q x).support => (Q x).coeff d)
  choose c hc using fun x => (Set.finite_range (M x)).bddAbove
  refine ⟨∑ x, exp (c x), fun σ z hz => ?_⟩
  unfold anorm
  refine le_trans (sum_le_sum (s:=univ) (g:=fun x => exp (c x)) ?_)
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  intro x _
  rw [expand le_rfl]
  refine (norm_sum_le _ _).trans (le_trans ?_ ((hM x σ).trans
    (exp_le_exp.mpr (hc x ⟨_,rfl⟩))))
  simp [mon,Finsupp.prod,norm_prod,hz]

theorem clear_coeff (P : ι → X → MvPolynomial ν A) :
    ∃ (d : ℤ) (R : ℝ), d ≠ 0 ∧ ∀ (j : ι) (n : ℕ) (J : Finset (ν →₀ ℕ)),
      let U := (d:A)^n • ∑ e ∈ J, coeff (tpow (P j) n) e
      (∀ x, IsIntegral ℤ (U x)) ∧
      (∀ σ : A →+* ℂ, ∑ x, ‖σ (U x)‖ ≤ J.card * exp (n*R)) := by
  obtain ⟨d,hd,hi⟩ := clear_base P
  let Q j x := MvPolynomial.C (d:A)*P j x
  choose r hr using fun j => base_arch (Q j)
  obtain ⟨R,hR⟩ := (Set.finite_range r).bddAbove
  refine ⟨d,R,hd,fun j n J => ?_⟩
  have he : (d:A)^n • ∑ e ∈ J, coeff (tpow (P j) n) e =
      ∑ e ∈ J, coeff (tpow (Q j) n) e := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [coeff,tpow,tpi,Q,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← map_pow,MvPolynomial.coeff_C_mul]
  dsimp only
  rw [he]
  constructor
  · intro x
    rw [Finset.sum_apply]
    exact IsIntegral.sum _ fun e _ => int_coeff_pow (hi j) n e x
  · intro σ
    simp only [Finset.sum_apply,map_sum]
    refine (sum_le_sum (fun x _ => norm_sum_le _ _)).trans ?_
    rw [sum_comm]
    have h (e : ν →₀ ℕ) : ∑ x, ‖σ (coeff (tpow (Q j) n) e x)‖ ≤ exp (n*R) := by
      have h₁ := (((hr j).pow n).cauchy e) σ
      have h₂ := mul_le_mul_of_nonneg_left (hR (Set.mem_range_self j)) (Nat.cast_nonneg (α:=ℝ) n)
      exact le_trans (by simpa [wt,Finsupp.sum] using h₁ : _ ≤ exp (n*r j)) (exp_le_exp.mpr h₂)
    exact (sum_le_sum (fun e _ => h e)).trans_eq (by simp)

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.clear_coeff
