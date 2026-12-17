import GeomComparison

/- A fixed bound for the energy of the image of each unit packet
suffices. The Frobenius loss depends only on the number of packet
lines, never on the exterior cutoff or on any of the orders. -/
namespace Erdos137.Scalar.Frame
open Erdos137.Relative NumberField Finset Matrix
open scoped Classical MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
variable {I M : Type} [Fintype I] [Fintype M]

def sq (x : M → ℂ) := ∑ j, ‖x j‖^2

theorem sq_nonneg (x : M → ℂ) : 0 ≤ sq x := sum_nonneg fun _ _ => _root_.sq_nonneg _

theorem quadratic (B : Matrix I M ℂ) (x : M → ℂ) :
    star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = (sq (B *ᵥ x) : ℂ) := by
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_conjTranspose,star_star,sq,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem row_bound (x y : M → ℂ) : ‖x ⬝ᵥ y‖^2 ≤ sq x * sq y := by
  unfold dotProduct sq
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem frobenius (B : Matrix I M ℂ) (x : M → ℂ) :
    sq (B *ᵥ x) ≤ (∑ i, sq (B i)) * sq x := by
  rw [sum_mul]
  exact sum_le_sum fun i _ => row_bound (B i) x

theorem domination (R : Matrix I M ℂ) (S : Matrix M M ℂ)
    (h : ∀ x, sq (R *ᵥ x) ≤ sq (S *ᵥ x)) : (Sᴴ*S - Rᴴ*R).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_conjTranspose_mul_self _).sub (isHermitian_conjTranspose_mul_self _)) ?_
  intro x
  rw [sub_mulVec,dotProduct_sub,quadratic,quadratic,sub_nonneg,Complex.real_le_real]
  exact h x

variable [DecidableEq M]

def form (B : Matrix M M ℂ) := (B⁻¹)ᴴ * B⁻¹

theorem form_inv (B : Matrix M M ℂ) (hB : B.det ≠ 0) : (form B)⁻¹ = B * Bᴴ := by
  rw [form,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
    ← Matrix.conjTranspose_nonsing_inv,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB)]

theorem form_det (B : Matrix M M ℂ) (hB : B.det ≠ 0) : (form B).det ≠ 0 := by
  rw [form,Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_nonsing_inv]
  simp [hB]

theorem bounded (B : Matrix M M ℂ) (hB : B.det ≠ 0) (R : Matrix I M ℂ)
    (h : ∑ i, sq ((R*B) i) ≤ 1) : (form B - Rᴴ * R).PosSemidef := by
  apply domination
  intro x
  have hh := (frobenius (R*B) (B⁻¹ *ᵥ x)).trans
    (mul_le_of_le_one_left (sq_nonneg _) h)
  rw [mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
    Matrix.mul_one] at hh
  exact hh

variable {E : Type} [Field E] [NumberField E]

def cost (v : InfinitePlace E) (B : Matrix M M ℂ) (u : M → E) :=
  sq ((fun i => v.embedding (u i)) ᵥ* B)

omit [NumberField E] [DecidableEq M] [Fintype I] in
theorem target_cost (v : InfinitePlace E) (Λ : ℝ) (rows : I → M → E) (B : Matrix M M ℂ) (i : I) :
    sq ((targetRows v Λ rows * B) i) = cost v B (rows i)/Λ^2 := by
  have he (j : M) : (targetRows v Λ rows * B) i j =
      ((fun i' => v.embedding (rows i i')) ᵥ* B) j / Λ := by
    simp only [Matrix.mul_apply,targetRows,Matrix.of_apply,vecMul,dotProduct,sum_div,div_mul_eq_mul_div]
  simp only [sq,cost,he,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sum_div]

omit [NumberField E] in
theorem fits (v : InfinitePlace E) (B : Matrix M M ℂ) (hB : B.det ≠ 0)
    (Λ C : ℝ) (rows : I → M → E) (hΛ : 0 < Λ)
    (hc : ∀ i, cost v B (rows i) ≤ C) (hb : (Fintype.card I:ℝ)*C ≤ Λ^2) :
    (form B - (targetRows v Λ rows)ᴴ * targetRows v Λ rows).PosSemidef := by
  apply bounded B hB
  simp_rw [target_cost]
  rw [← sum_div,div_le_one (by positivity)]
  exact (sum_le_sum (fun i _ => hc i)).trans (by simpa using hb)

end
end Erdos137.Scalar.Frame
