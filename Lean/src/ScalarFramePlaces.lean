import ScalarFrameStepMean
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

namespace Erdos137.Scalar.Frame.Polar
open Finset Matrix NumberField InfinitePlace
open scoped Classical BigOperators ComplexConjugate
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {n : ℕ}

theorem norm_star (A : Matrix I J ℂ) :
    logNorm (A.map (starRingEnd ℂ)) = logNorm A := by
  have he : (A.map (starRingEnd ℂ)) * (A.map (starRingEnd ℂ))ᴴ = (A*Aᴴ)ᵀ := by
    ext i j
    simp [Matrix.mul_apply,Complex.star_def,mul_comm]
  rw [logNorm,logNorm,he,det_transpose]

theorem star_price (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
    (S : I ⊕ Coordinates n J → ℝ) (a : Option J) (σ : K →+* ℂ) :
    stepLog M o (fun _ => S) a (star σ) = stepLog M o (fun _ => S) a σ := by
  have h (l : ℕ) : prefixLog M o (fun _ => S) (star σ) l = prefixLog M o (fun _ => S) σ l := by
    unfold prefixLog
    conv_rhs => rw [← norm_star]
    refine congrArg logNorm ?_
    ext i j
    simp only [Reverse.front,Cold.squareRows,submatrix_apply,id_eq,mul_diagonal,Cold.overC,
      Matrix.map_apply,map_mul,Complex.conj_ofReal]
    rfl
  exact congrArg₂ (· - ·) (h _) (h _)

variable [IsTotallyComplex K]
theorem all_places (f : (K →+* ℂ) → ℝ) (hf : ∀ σ, f (star σ) = f σ) :
    (∑ σ, f σ) = (Module.finrank ℚ K:ℝ) *
      ((Fintype.card (InfinitePlace K):ℝ)⁻¹ * ∑ v : InfinitePlace K, f v.embedding) := by
  have hm (v : InfinitePlace K) : mult v = 2 := (IsTotallyComplex.isComplex v).mult_eq_two
  have hcard : Module.finrank ℚ K = Fintype.card (InfinitePlace K) * 2 := by
    rw [← sum_mult_eq]
    simp [hm]
  have h (v : InfinitePlace K) (σ : K →+* ℂ) (he : mk σ = v) : f σ = f v.embedding := by
    subst v
    rcases embedding_mk_eq σ with he|he
    · rw [he]
    exact (hf σ).symm.trans (congrArg f he.symm)
  rw [← univ.sum_fiberwise (fun σ : K →+* ℂ => mk σ),hcard,Nat.cast_mul,mul_comm (Fintype.card (InfinitePlace K):ℝ),mul_assoc,
    ← mul_assoc (Fintype.card (InfinitePlace K):ℝ),mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (fun σ hσ => h v σ (mem_filter.mp hσ).2),
    sum_const,card_filter_mk_eq,hm,nsmul_eq_mul]

end
end Erdos137.Scalar.Frame.Polar
