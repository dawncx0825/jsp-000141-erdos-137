import PriceFlatten
import PriceIndices

namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Sink Finset Setting
open scoped Classical
noncomputable section
variable {E X I : Type} [Field E] [Fintype I] {S C : I → Type}
    {T D : ∀ i, ℕ → Request (S i) (C i) X} {m : I → ℕ} {w k N : ℕ}
    (L : ∀ i, ∀ a : Fin (m i), Lane E (T i a) (D i a) w k)
    (F : ∀ i, (Fin (m i) → E) →ₗ[E] (Space E N × (Fin (m i) → E)))
    (R : Space E N ≃ₗ[E] Space E N)
    (s : ∀ i, S i ⊕ X) (h : ℕ) (q : Fin (2*N+1) → ℕ)

def groupCut := midCut (T:=fun p : Channels m => T p.1 p.2)
    (D:=fun p => D p.1 p.2) (fun p => s p.1) h q (middleMat F R)

variable [LinearOrder (Channels m)] (V U : Whole m k → ℕ)
    (hv : ∀ i a j, V ⟨i,a,j⟩ = Lane.inputOrder (T i a) (D i a) w k (s i) j)
    (he : ∀ i a j, U ⟨i,a,j⟩ = Lane.outputOrder (T i a) (D i a) w k (s i) j)

set_option maxHeartbeats 510000 in
include hv he in
theorem group_vol {z : E} (g : Vol (groupCut (T:=T) (D:=D) F R s h q) z) :
    Vol ((obsMatrix (fun i => panelMap (L i) (F i)) R).submatrix
      (fun i : Live V h => i.val) (fun j : Live (Sum.elim q U) h => j.val)) z := by
  unfold groupCut at g
  have hvol := cable_vol (z:=z) (T:=fun p : Channels m => T p.1 p.2)
    (D:=fun p => D p.1 p.2) (lanes L) (fun p => s p.1) h q (middleMat F R)
  have ha := hvol (index_change g)
  refine transport (index_change ha) (Equiv.subtypeEquiv (gather m k) ?_)
    (Equiv.subtypeEquiv (Equiv.sumCongr (Equiv.refl _) (gather m k)) ?_) ?_
  · rintro ⟨⟨i,a⟩,j⟩
    exact (congrArg (h ≤ ·) (hv i a j)).symm.to_iff
  · rintro (b | ⟨⟨i,a⟩,j⟩)
    · exact Iff.rfl
    exact (congrArg (h ≤ ·) (he i a j)).symm.to_iff
  · exact fun i j => flattened L F R i.val j.val

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.group_vol
