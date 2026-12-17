import ScalarMeter

/- Quantitative version of simultaneous approximation: the same
aligned family has both the asymptotic volume and uniform norm bounds
in the two directions. -/
namespace Erdos137.Scalar.Frame
open NumberField Filter Topology Finset Matrix Module
open scoped Classical ComplexConjugate
noncomputable section
variable {I U : Type} [Fintype I] [NormedAddCommGroup U] [InnerProductSpace ℂ U]

theorem orthogonal_sum {u : I → U} (hu : Orthonormal ℂ u) (c : I → ℂ) :
    ‖∑ i, c i • u i‖^2 = ∑ i, ‖c i‖^2 := by
  have h := hu.inner_sum c c univ
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  refine h.trans ?_
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem near_bound [Nonempty I] {u x : I → U} (hu : Orthonormal ℂ u)
    (hx : ∀ i, ‖x i-u i‖ ≤ 1/(2*Fintype.card I)) (c : I → ℂ) :
    ‖∑ i, c i • x i‖^2 ≤ 4*(∑ i, ‖c i‖^2) ∧
      (∑ i, ‖c i‖^2) ≤ 4*‖∑ i, c i • x i‖^2 := by
  let a := ∑ i, c i • x i
  let b := ∑ i, c i • u i
  have he (i : I) : ‖c i‖ ≤ ‖b‖ := by
    have h := norm_inner_le_norm (𝕜:=ℂ) (u i) b
    rw [hu.inner_right_fintype c i,hu.norm_eq_one i,one_mul] at h
    exact h
  have hh : ‖a-b‖ ≤ ‖b‖/2 := by
    unfold a
    rw [show b = ∑ i, c i • u i from rfl,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g:=fun _ => ‖b‖*(1/(2*Fintype.card I))) fun i _ => ?_).trans ?_
    · rw [← smul_sub,norm_smul]
      exact mul_le_mul (he i) (hx i) (norm_nonneg _) (norm_nonneg _)
    · rw [sum_const,card_univ,nsmul_eq_mul]
      have hn : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      exact le_of_eq (by field_simp; rfl)
  have hl := abs_le.mp ((abs_norm_sub_norm_le a b).trans hh)
  rw [← orthogonal_sum hu c]
  change ‖a‖^2 ≤ 4*‖b‖^2 ∧ ‖b‖^2 ≤ 4*‖a‖^2
  constructor
  · nlinarith [norm_nonneg a,norm_nonneg b]
  · nlinarith [norm_nonneg a,norm_nonneg b]

end
end Erdos137.Scalar.Frame
