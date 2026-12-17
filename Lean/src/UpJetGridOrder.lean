import UpJetGridPositions

namespace Erdos137.Calibration.Edge
open Finset Real Erdos137.PrimeSplit OAI.NumberTheory.Beal
open scoped Classical
noncomputable section
variable {G M F : ℕ}

/-- The rows are scheduled from high level number to low level number,
and within each row all candidates precede all fillers. -/
def rowIndex (G M F : ℕ) :
    (Fin G × (Fin M ⊕ Fin F)) ≃ Fin (G*(M+F)) :=
  (Equiv.prodCongr Fin.revPerm finSumFinEquiv).trans finProdFinEquiv

def candidate (G M F : ℕ) : Fin G × Fin M ↪ Fin (G*(M+F)) where
  toFun k := rowIndex G M F (k.1,.inl k.2)
  inj' := by
    intro i j h
    have h' := (rowIndex G M F).injective h
    exact Prod.ext (Prod.mk.inj h').1 (Sum.inl.inj (Prod.mk.inj h').2)

def filler (G M F : ℕ) : Fin G × Fin F ↪ Fin (G*(M+F)) where
  toFun k := rowIndex G M F (k.1,.inr k.2)
  inj' := by
    intro i j h
    have h' := (rowIndex G M F).injective h
    exact Prod.ext (Prod.mk.inj h').1 (Sum.inr.inj (Prod.mk.inj h').2)

theorem candidate_apply (p : Fin G) (i : Fin M) :
    candidate G M F (p,i) = rowIndex G M F (p,.inl i) := rfl
theorem filler_apply (p : Fin G) (i : Fin F) :
    filler G M F (p,i) = rowIndex G M F (p,.inr i) := rfl

theorem index_eq (p : Fin G) (k : Fin M ⊕ Fin F) :
    (rowIndex G M F (p,k)).val =
      (M+F)*(G-1-p.val) + (finSumFinEquiv k).val := by
  simp [rowIndex,finProdFinEquiv,Fin.revPerm,Fin.rev,add_comm]
  left; omega

theorem earlier_row {p q : Fin G} (h : p < q) (k j : Fin M ⊕ Fin F) :
    (rowIndex G M F (q,k)).val < (rowIndex G M F (p,j)).val := by
  rw [index_eq,index_eq]
  have hle := Nat.mul_le_mul_left (M+F) (show G-1-q.val+1 ≤ G-1-p.val by omega)
  rw [Nat.mul_succ] at hle
  have hk : (finSumFinEquiv k).val < M+F := (finSumFinEquiv k).isLt
  omega

theorem before_fillers (p : Fin G) (i : Fin M) (j : Fin F) :
    (candidate G M F (p,i)).val < (filler G M F (p,j)).val := by
  rw [candidate_apply,filler_apply]
  rw [index_eq,index_eq]
  apply Nat.add_lt_add_left
  change i.val < M+j.val
  omega

theorem candidate_order (p : Fin G) {i j : Fin M} (h : i < j) :
    (candidate G M F (p,i)).val < (candidate G M F (p,j)).val := by
  rw [candidate_apply,candidate_apply]
  rw [index_eq,index_eq]
  exact Nat.add_lt_add_left h _

theorem filler_order (p : Fin G) {i j : Fin F} (h : i < j) :
    (filler G M F (p,i)).val < (filler G M F (p,j)).val := by
  rw [filler_apply,filler_apply]
  rw [index_eq,index_eq]
  apply Nat.add_lt_add_left
  change M+i.val < M+j.val
  exact Nat.add_lt_add_left h _

def table (A : Fin G → Fin M → ℝ) (B : Fin G → Fin F → ℝ)
    (i : Fin (G*(M+F))) : ℝ :=
  let k := (rowIndex G M F).symm i
  Sum.elim (A k.1) (B k.1) k.2

theorem candidate_at (A : Fin G → Fin M → ℝ) (B : Fin G → Fin F → ℝ)
    (p : Fin G) (i : Fin M) :
    table A B (candidate G M F (p,i)) = A p i := by
  simp [table,candidate_apply]

theorem filler_at (A : Fin G → Fin M → ℝ) (B : Fin G → Fin F → ℝ)
    (p : Fin G) (i : Fin F) :
    table A B (filler G M F (p,i)) = B p i := by
  simp [table,filler_apply]

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.earlier_row
#print axioms Erdos137.Calibration.Edge.before_fillers
#print axioms Erdos137.Calibration.Edge.filler_order
