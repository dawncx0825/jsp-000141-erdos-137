import PriceBlock
import PriceIgnore
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Finset
open scoped Classical
noncomputable section
variable {E I J : Type} [Field E]

theorem transpose [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {X : Matrix I J E} {x : E} (h : Vol X x) : Vol Xᵀ x := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm,?_⟩
  have ht : Xᵀ.submatrix e.symm id = ((X.submatrix e id)ᵀ).submatrix e.symm e.symm := by
    ext; simp
  rw [ht,det_submatrix_equiv_self,det_transpose,he]

variable [LinearOrder I] [Fintype I] {A B : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  (f : I → Prop) [DecidablePred f] (X : ∀ i, Matrix (A i) (B i) E)
  (Y : ∀ i, A i → E)

abbrev Opt (p : Prop) := {u : Unit // p}

def regroup (B : I → Type) : ((Σ i, B i) ⊕ Subtype f) ≃ (Σ i, B i ⊕ Opt (f i)) where
  toFun
    | .inl ⟨i,j⟩ => ⟨i,.inl j⟩
    | .inr i => ⟨i.val,.inr ⟨(),i.property⟩⟩
  invFun
    | ⟨i,.inl j⟩ => .inl ⟨i,j⟩
    | ⟨i,.inr j⟩ => .inr ⟨i,j.property⟩
  left_inv x := by rcases x with ⟨i,j⟩|i <;> rfl
  right_inv x := by rcases x with ⟨i,j|⟨⟨⟩,h⟩⟩ <;> rfl

def singleCol (i : I) : Matrix (A i) (Opt (f i)) E := of fun j _ => Y i j
def bank : Matrix (Σ i, A i) I E := of fun j i => if j.1 = i then Y j.1 j.2 else 0
def shortBank := (bank Y).submatrix id (fun i : Subtype f => i.val)

theorem gathered (h : ∀ i, Vol (fromCols (X i) (singleCol f Y i)) 1) :
    Vol (fromCols (blockDiagonal' X) (shortBank f Y)) 1 := by
  let Z (i : I) := fromCols (X i) (singleCol f Y i)
  have h₀ := (family Z _ h).reindex (Equiv.refl _) (regroup f B)
  have he : (blockDiagonal' Z).submatrix (Equiv.refl _) (regroup f B) =
      fromCols (blockDiagonal' X) (shortBank f Y) := by
    ext ⟨i,a⟩ j
    rcases j with ⟨j,b⟩|⟨j,hj⟩
    · change blockDiagonal' Z ⟨i,a⟩ ⟨j,.inl b⟩ = blockDiagonal' X ⟨i,a⟩ ⟨j,b⟩
      by_cases hi : i = j
      · subst j; rw [blockDiagonal'_apply_eq,blockDiagonal'_apply_eq];rfl
      · rw [blockDiagonal'_apply_ne _ _ _ hi,blockDiagonal'_apply_ne _ _ _ hi]
    · change blockDiagonal' Z ⟨i,a⟩ ⟨j,.inr ⟨(),hj⟩⟩ = if i = j then Y i a else 0
      by_cases hi : i = j
      · subst j; rw [blockDiagonal'_apply_eq,ite_eq_left rfl];rfl
      · rw [blockDiagonal'_apply_ne _ _ _ hi,ite_eq_right hi]
  simpa only [he,prod_const_one] using h₀

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.gathered
