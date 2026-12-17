import ScalarGram

/- Construct the complex bases directly from the prescribed metric
isomorphisms and the actual coefficient rows. -/
namespace Erdos137.Scalar
open NumberField Filter Topology Matrix Module
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

def evaluate (v : InfinitePlace K) (E : (Fin (n+1) → ℂ) ≃ₗ[ℂ] U) :
    (Fin (n+1) → K) →+ U where
  toFun x := E (fun i => v.embedding (x i))
  map_zero' := by simp; rfl
  map_add' x y := by
    change E _ = E _ + E _
    rw [← map_add]
    congr 1
    ext i
    simp

theorem evaluate_smul (v : InfinitePlace K) (E : (Fin (n+1) → ℂ) ≃ₗ[ℂ] U)
    (c : K) (x : Fin (n+1) → K) :
    evaluate v E (c • x) = v.embedding c • evaluate v E x := by
  change E _ = v.embedding c • E _
  rw [← map_smul]
  congr 1
  ext i
  simp

theorem evaluated_basis (v : InfinitePlace K) (E : (Fin (n+1) → ℂ) ≃ₗ[ℂ] U)
    (A : Matrix (Fin 2) (Fin 2) K) (ha : A.det ≠ 0) :
    ∃ b : Basis (Fin (n+1))ᵒᵈ ℂ U, ∀ i, evaluate v E (rho n A i) = b i := by
  classical
  have hd : (v.embedding.mapMatrix (rho n A)).det ≠ 0 := by
    rw [← RingHom.map_det,rho_det]
    exact (map_ne_zero _).mpr (pow_ne_zero _ ha)
  let t := basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_det_ne_zero hd)
  refine ⟨(t.map E).reindex OrderDual.toDual,?_⟩
  intro i
  have he : ((t.map E).reindex OrderDual.toDual) (OrderDual.toDual i) = E (t i) := by
    rw [Basis.reindex_apply,Basis.map_apply]
    rfl
  refine Eq.trans ?_ he.symm
  unfold t
  rw [coe_basisOfPiSpaceOfLinearIndependent]
  rfl

variable [IsTotallyComplex K]

theorem metric_rows (A : Matrix (Fin 2) (Fin 2) K) (ha : A.det ≠ 0)
    (E : InfinitePlace K → (Fin (n+1) → ℂ) ≃ₗ[ℂ] U) :
    ∃ R : ℕ → Matrix (Fin (n+1)) (Fin (n+1)) K,
      (∀ k q, Monotone q → Adapted (rowLevel A q) q (R k)) ∧
      ∀ (v : InfinitePlace K) (q : Fin (n+1) → ℕ) m,
        Tendsto (fun k => logVol (fun i : {i // m ≤ q i} =>
          evaluate v (E v) (R k i.val))) atTop (𝓝 0) := by
  choose b hb using fun v => evaluated_basis v (E v) A ha
  exact metric_flags A ha (fun v => evaluate v (E v))
    (fun v => evaluate_smul v (E v)) b hb

end
end Erdos137.Scalar
