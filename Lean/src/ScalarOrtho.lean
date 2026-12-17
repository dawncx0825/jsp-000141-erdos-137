import ScalarApprox
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/- Gram--Schmidt in descending order, followed by one triangular
approximation over K for all archimedean places simultaneously. -/
namespace Erdos137.Scalar
open NumberField InfinitePlace Filter Topology Matrix Module InnerProductSpace
noncomputable section

variable {n : ℕ} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

theorem ortho_triangular (b : Basis (Fin n)ᵒᵈ ℂ U) :
    ∃ T : Matrix (Fin n) (Fin n) ℂ, (∀ i j, j < i → T i j = 0) ∧
      (∀ i, T i i ≠ 0) ∧ Orthonormal ℂ (fun i => ∑ j, T i j • b j) := by
  let v := gramSchmidtNormed ℂ b
  let T : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => b.repr (v i) j)
  have ht (i j : Fin n) (h : j < i) : T i j = 0 := by
    have hz {i j : (Fin n)ᵒᵈ} (h : i < j) : b.repr (v i) j = 0 := by
      unfold v gramSchmidtNormed
      rw [map_smul,Finsupp.smul_apply,gramSchmidt_triangular h b,smul_zero]
    exact hz (i := OrderDual.toDual i) (j := OrderDual.toDual j) h
  refine ⟨T,ht,?_,?_⟩
  · have hu : LinearIndependent ℂ v := gramSchmidtNormed_linearIndependent b.linearIndependent
    have hs : Submodule.span ℂ (Set.range v) = ⊤ :=
      (span_gramSchmidtNormed_range b).trans ((span_gramSchmidt ℂ b).trans b.span_eq)
    have hd : T.det ≠ 0 := by
      rw [← det_transpose]
      have hz := (b.isUnit_det (Basis.mk hu hs.ge)).ne_zero
      rw [Basis.det_apply,Basis.coe_mk,← det_submatrix_equiv_self
        (OrderDual.toDual : Fin n ≃ (Fin n)ᵒᵈ)] at hz
      exact hz
    rw [Matrix.det_of_isUpperTriangular (M := T) (by exact fun _ _ h => ht _ _ h)] at hd
    exact fun i => Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ _)
  · have he (i : Fin n) : ∑ j, T i j • b j = v i := b.sum_repr (v i)
    simp_rw [he]
    have hv : Orthonormal ℂ v := gramSchmidtNormed_orthonormal b.linearIndependent
    exact hv

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

theorem near_orthonormal (b : InfinitePlace K → Basis (Fin n)ᵒᵈ ℂ U) :
    ∃ (M : ℕ → Matrix (Fin n) (Fin n) K) (u : InfinitePlace K → Fin n → U),
      (∀ k i j, j < i → M k i j = 0) ∧ (∀ k, (M k).det ≠ 0) ∧
      (∀ v, Orthonormal ℂ (u v)) ∧ ∀ (v : InfinitePlace K) i,
        Tendsto (fun k => ∑ j, v.embedding (M k i j) • b v j) atTop (𝓝 (u v i)) := by
  choose T hu hd ho using fun v => ortho_triangular (b v)
  obtain ⟨M,hm,hdet,hlim⟩ := weak_triangular T hu hd
  refine ⟨M,fun v i => ∑ j, T v i j • b v j,hm,hdet,ho,?_⟩
  intro v i
  exact tendsto_finsetSum _ (fun j _ => (hlim v i j).smul tendsto_const_nhds)

end
end Erdos137.Scalar
