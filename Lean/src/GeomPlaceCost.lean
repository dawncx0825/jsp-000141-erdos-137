import GeomRealPrice

/- The orientation is chosen once per infinite place. Only the original
   archimedean kernel and the variance need to be invariant under
   conjugation. The auxiliary translated endpoints need not be. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Finset NumberField Real
open scoped Classical BigOperators ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}

namespace Pieces
variable (J : Pieces E)

theorem conjugate_related (σ : E →+* ℂ) (i j : Fin J.N) :
    (∀ x, ComplexEmbedding.conjugate σ (J.label i x) =
      conj (ComplexEmbedding.conjugate σ (J.label j x))) ↔
    (∀ x, σ (J.label i x) = conj (σ (J.label j x))) := by
  constructor
  · intro h x
    simpa using congrArg (fun z : ℂ => conj z) (h x)
  · intro h x
    simp [h]

theorem conjugate_arch (κ : ℝ) (σ : E →+* ℂ) :
    J.archAt κ (ComplexEmbedding.conjugate σ) = J.archAt κ σ := by
  simp only [archAt,crossed,J.conjugate_related σ]

end Pieces

namespace Batch
variable [Finite X] (B : Batch E A) {κ : ℝ}

theorem conjugate_variance (κ : ℝ) (i : Fin B.d) (σ : E →+* ℂ) :
    B.varianceBill κ i (ComplexEmbedding.conjugate σ) = B.varianceBill κ i σ := by
  let : Fintype X := Fintype.ofFinite X
  refine sum_congr rfl fun j _ => congrArg (B.J.m κ j * ·) ?_
  let f (x : X) := σ (B.J.label j (B.signal i x : E))
  change (𝔼 x, ‖conj (f x) - (𝔼 z, conj (f z))‖^2) =
    (𝔼 x, ‖f x - (𝔼 z, f z)‖^2)
  have he : (𝔼 z, conj (f z)) = conj (𝔼 z, f z) := by simp [expect,NNRat.smul_def]
  simp only [he,← map_sub,Complex.norm_conj]

theorem shifted_at (hk : 0 < κ) (i : Fin B.d) (σ : E →+* ℂ) :
    B.shiftedPrice hk i σ ≤ B.J.archAt κ σ + B.J.width κ * Erdos137.Up.loose B.J.N B.Y +
      (B.varianceBill κ i σ - B.J.width κ * B.Y^2) * (2*(B.Y+1)^2)⁻¹ := by
  apply B.local_le hk
  refine ⟨B.moved hk σ,2 * ∑ j, (B.moved hk σ).pivot j,le_rfl,?_⟩
  rw [shiftedPrice,moved,← B.J.shifted_eq σ hk B.log_pos]
  exact le_of_eq (by ring)

def nodePrice (hk : 0 < κ) (i : Fin B.d) (σ : E →+* ℂ) :=
  B.nodeBill hk i σ + B.J.price κ (B.lower hk σ) (B.upper hk σ)

theorem node_at (hk : 0 < κ) (i : Fin B.d) (σ : E →+* ℂ) :
    B.nodePrice hk i (InfinitePlace.mk σ).embedding ≤
      B.J.archAt κ σ + B.J.width κ * Erdos137.Up.loose B.J.N B.Y +
      (B.varianceBill κ i σ - B.J.width κ * B.Y^2) * (2*(B.Y+1)^2)⁻¹ := by
  refine (B.price_le hk i _ (B.nodeBill_le hk i _)).trans ?_
  have h := B.shifted_at hk i (InfinitePlace.mk σ).embedding
  rcases InfinitePlace.embedding_mk_eq σ with he | he
  · simpa only [he] using h
  · simpa only [he,B.J.conjugate_arch,B.conjugate_variance] using h

theorem place_cost (hk : 0 < κ) (hb : B.Admissible) :
    B.ω * (∑ i, 𝔼 σ : E →+* ℂ, B.nodePrice hk i (InfinitePlace.mk σ).embedding) ≤
      B.cost κ Erdos137.Up.loose := B.average_cost hk hb _ _ (B.node_at hk)

end Batch
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Batch.place_cost
