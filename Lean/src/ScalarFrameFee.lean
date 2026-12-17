import ScalarBasisBound
import Mathlib.Analysis.InnerProductSpace.GramMatrix

namespace Erdos137.Scalar.Frame
open NumberField Module Matrix Finset Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
variable {I J U V E : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Field E]
    [AddCommGroup V] [Module E V]

omit [DecidableEq I] in
theorem gram_change (A : Matrix I I ℂ) (x y : I → U)
    (hy : ∀ i, ∑ j, A i j • x j = y i) :
    rowGram y = (Aᵀ)ᴴ * (rowGram x * Aᵀ) := by
  ext i j
  change inner ℂ (y i) (y j) = _
  rw [← hy i,← hy j,← Matrix.star_dotProduct_gram_mulVec]
  simp only [Matrix.mul_apply,transpose_apply,conjTranspose_apply,
    dotProduct,mulVec,Pi.star_apply]
  rfl

theorem logVol_change (A : Matrix I I ℂ) (ha : A.det ≠ 0)
    (x y : I → U) (hx : LinearIndependent ℂ x)
    (hy : ∀ i, ∑ j, A i j • x j = y i) :
    logVol y = Real.log ‖A.det‖ + logVol x := by
  have hn : (rowGram x).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hx
  rw [logVol,gram_change A x y hy,det_mul,det_mul,det_conjTranspose,
    det_transpose,norm_mul,norm_mul,norm_star,Real.log_mul (norm_ne_zero_iff.mpr ha)
      (mul_ne_zero (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr ha)),
    Real.log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr ha),logVol]
  ring

theorem logVol_perm (x : J → U) (e : I ≃ J) : logVol (x ∘ e) = logVol x := by
  change Real.log ‖((rowGram x).submatrix e e).det‖/2 = _
  rw [Matrix.det_submatrix_equiv_self]
  rfl

omit [DecidableEq J] in
theorem level_basis_change (x : I → V) (y : J → V) (hx : LinearIndependent E x)
    (hy : LinearIndependent E y) (he : Submodule.span E (Set.range x) =
      Submodule.span E (Set.range y)) :
    ∃ (e : I ≃ J) (A : Matrix I I E), A.det ≠ 0 ∧ ∀ i, ∑ j, A i j • x j = y (e i) := by
  have hc : Fintype.card I = Fintype.card J := by
    rw [← finrank_span_eq_card hx,← finrank_span_eq_card hy,he]
  let e := Fintype.equivOfCardEq hc
  have hv (i : I) : y (e i) ∈ Submodule.span E (Set.range x) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun E).mp (hv i)
  refine ⟨e,Matrix.of A,?_,hA⟩
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_rows_iff_isUnit]
  refine LinearIndependent.of_comp (Fintype.linearCombination E x) ?_
  have hz : (Fintype.linearCombination E x) ∘ (Matrix.of A).row = y ∘ e := by
    funext i
    rw [Function.comp_apply,Fintype.linearCombination_apply]
    exact hA i
  rw [hz]
  exact hy.comp e e.injective

variable [NumberField E] {n : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem evaluation_free (v : InfinitePlace E) (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hb : B.det ≠ 0) (R : Matrix (Fin (n+1)) (Fin (n+1)) E) (hd : R.det ≠ 0)
    (f : I → Fin (n+1)) (hf : Function.Injective f) :
    LinearIndependent ℂ (fun i => evaluate v (normEquiv B hb) (R (f i))) := by
  have h : (v.embedding.mapMatrix R).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).mpr hd
  exact ((Matrix.linearIndependent_rows_of_det_ne_zero h).comp f hf).map'
    (normEquiv B hb).toLinearMap (LinearEquiv.ker _)

theorem fee_change (v : InfinitePlace E) (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hb : B.det ≠ 0) (R : Matrix (Fin (n+1)) (Fin (n+1)) E) (hd : R.det ≠ 0)
    (f : I → Fin (n+1)) (hf : Function.Injective f)
    (y : J → (Fin (n+1) → E)) (e : I ≃ J)
    (A : Matrix I I E) (ha : A.det ≠ 0) (hy : ∀ i, ∑ j, A i j • R (f j) = y (e i)) :
    let φ := evaluate v (normEquiv B hb)
    Real.log ‖v.embedding A.det‖ = logVol (φ ∘ y) - logVol (fun i => φ (R (f i))) := by
  intro φ
  have h : (v.embedding.mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).mpr ha
  have he (i : I) : ∑ j, (v.embedding.mapMatrix A) i j • φ (R (f j)) =
      ((φ ∘ y) ∘ e) i := by
    rw [Function.comp_apply,Function.comp_apply,← hy,map_sum]
    simp only [φ,evaluate_smul]
    rfl
  have hle := logVol_change _ h _ _ (evaluation_free v B hb R hd f hf) he
  rw [logVol_perm,← RingHom.map_det] at hle
  exact eq_sub_of_add_eq hle.symm

end
end Erdos137.Scalar.Frame
