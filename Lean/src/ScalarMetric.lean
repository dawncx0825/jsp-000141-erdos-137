import ScalarOrtho
import ScalarNested

/- The basis changes used for the metric estimate preserve *all* old,
new, and intermediate increasing-order row flags, including ties. -/
namespace Erdos137.Scalar
open NumberField InfinitePlace Filter Topology Matrix Module Submodule
noncomputable section
variable {K : Type} [Field K] {n : ℕ}

theorem adapted_triangular (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0)
    (q : Fin (n+1) → ℕ) (hq : Monotone q)
    (T : Matrix (Fin (n+1)) (Fin (n+1)) K) (hd : T.det ≠ 0)
    (ht : ∀ i j, j < i → T i j = 0) :
    Adapted (rowLevel A q) q (T * rho n A) := by
  have hli : LinearIndependent K (T * rho n A) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (by
      rw [Matrix.det_mul,rho_det]; exact mul_ne_zero hd (pow_ne_zero _ hA))
  intro m
  let y := fun i : {i // m ≤ q i} => (T * rho n A) i.val
  have hi : LinearIndependent K y := hli.comp _ Subtype.val_injective
  refine ⟨Submodule.eq_of_le_of_finrank_eq ?_ ?_,hi⟩
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : (T * rho n A) i.val =
        ∑ j : Fin (n+1), T i.val j • rho n A j := by
      ext k
      simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (T * rho n A) i.val ∈ rowLevel A q m
    rw [he]
    apply Submodule.sum_mem
    intro j _
    rcases lt_or_ge j i.val with h|h
    · rw [ht _ _ h,zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (subset_span ⟨⟨j,i.property.trans (hq h)⟩,rfl⟩)
  · rw [finrank_span_eq_card hi,row_dimension _ hA,Fintype.card_subtype]

variable [NumberField K] [IsTotallyComplex K]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

theorem near_rows (A : Matrix (Fin 2) (Fin 2) K) (ha : A.det ≠ 0)
    (π : InfinitePlace K → (Fin (n+1) → K) →+ U)
    (hπ : ∀ v c x, π v (c • x) = v.embedding c • π v x)
    (b : InfinitePlace K → Basis (Fin (n+1))ᵒᵈ ℂ U)
    (hb : ∀ v i, π v (rho n A i) = b v i) :
    ∃ (R : ℕ → Matrix (Fin (n+1)) (Fin (n+1)) K)
      (u : InfinitePlace K → Fin (n+1) → U),
      (∀ k q, Monotone q → Adapted (rowLevel A q) q (R k)) ∧
      (∀ v, Orthonormal ℂ (u v)) ∧ ∀ v i, Tendsto (fun k => π v (R k i)) atTop (𝓝 (u v i)) := by
  obtain ⟨M,u,hu,hd,ho,ht⟩ := near_orthonormal b
  refine ⟨fun k => M k * rho n A,u,
    fun k q hq => adapted_triangular A ha q hq (M k) (hd k) (hu k),ho,?_⟩
  intro v i
  have he (k : ℕ) : π v ((M k * rho n A) i) =
      ∑ j, v.embedding (M k i j) • b v j := by
    have hm : (M k * rho n A) i = ∑ j : Fin (n+1), M k i j • rho n A j := by
      ext l
      simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [hm,map_sum]
    simp only [hπ,hb]
  simp_rw [he]
  exact ht v i

end
end Erdos137.Scalar
