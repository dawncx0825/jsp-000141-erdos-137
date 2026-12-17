import ScalarFrameEstimate
import ScalarFrameGS
import ScalarFrameFront

namespace Erdos137.Scalar.Frame.Cold
open Finset NumberField Matrix Reverse
open scoped Classical BigOperators
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {n : ℕ}

def squareRows (B : Matrix (Fin n) I (𝓞 K)) (e : Fin n ≃ I) (σ : K →+* ℂ)
    (S : I → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (overC B σ).submatrix id e * diagonal fun i => (S (e i):ℂ)

omit [Fintype I] [NumberField K] in
theorem square_ne (B : Matrix (Fin n) I (𝓞 K)) (e : Fin n ≃ I) (σ : K →+* ℂ)
    (S : I → ℝ) (hS : ∀ i, 0 < S i) (hb : (B.submatrix id e).det ≠ 0) :
    (squareRows B e σ S).det ≠ 0 := by
  let f := σ.comp (algebraMap (𝓞 K) K)
  rw [squareRows,det_mul,det_diagonal]
  refine mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hS (e i)).ne')
  change (f.mapMatrix (B.submatrix id e)).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero_iff σ σ.injective).mpr (show ((B.submatrix id e).det:K) ≠ 0
    from fun h => hb (RingOfIntegers.ext h))

theorem row_sq (U : Matrix (Fin n) (Fin n) ℂ) (hu : U * Uᴴ = 1) (i : Fin n) :
    ∑ j, ‖U i j‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  have h := congrArg (fun T : Matrix (Fin n) (Fin n) ℂ => T i i) hu
  simpa only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Matrix.one_apply_eq,Complex.ofReal_sum,Complex.ofReal_one] using h

theorem scaled_gs (B : Matrix (Fin n) I (𝓞 K)) (e : Fin n ≃ I) (σ : K →+* ℂ)
    (S : I → ℝ) (hS : ∀ i, 0 < S i) (hb : (B.submatrix id e).det ≠ 0) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (ν : Fin n → ℝ), U.IsLowerTriangular ∧
      (∀ i, U i i = 1) ∧ (∀ i, 0 < ν i) ∧
      (∀ i, (∑ j, ‖(U * overC B σ) i j‖ ^ 2 * S j ^ 2) = ν i ^ 2) ∧
      (∀ k, logNorm (Reverse.front (squareRows B e σ S) k) =
        ∑ i : Before n k, Real.log (ν i.val)) := by
  let M := squareRows B e σ S
  obtain ⟨U,Q,ν,hl,hd,hp,he,hq,_⟩ := triangular_basis M (square_ne B e σ S hS hb)
  refine ⟨U,ν,hl,hd,hp,?_,front_volume U M Q ν hl hd hp he hq⟩
  intro i
  have hx (j : Fin n) : (U * overC B σ) i (e j) * S (e j) = ν i * Q i j := by
    rw [← he]
    unfold M squareRows
    rw [← Matrix.mul_assoc,mul_diagonal]
    rfl
  trans ∑ j, ν i ^ 2 * ‖Q i j‖ ^ 2
  · symm
    refine Fintype.sum_equiv e _ _ fun j => ?_
    have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hx j)
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] using h.symm
  rw [← mul_sum,row_sq Q hq,mul_one]

end
end Erdos137.Scalar.Frame.Cold
