import PriceDormant
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Finset
open scoped Classical
noncomputable section
variable {E I : Type} [Field E] [LinearOrder I] [Fintype I] {A B : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
  (f : I → Prop) [DecidablePred f] (X : ∀ i, Matrix (A i) (B i) E)
  (Y : ∀ i, A i → E)
  (J : Type) [Fintype J] [DecidableEq J]

def incMain (J : Type) := Sum.map (id : J → J) (fun i : Subtype f => i.val)
def side (J : Type) [DecidableEq J] := fromBlocks (1 : Matrix J J E) 0 0 (shortBank f Y)ᵀ
def bypass (J : Type) [DecidableEq J] := fromBlocks (1 : Matrix J J E) 0 0 (bank Y)ᵀ
def free (J : Type) := fromCols (0 : Matrix (Σ i, B i) J E) (blockDiagonal' X)ᵀ

theorem sink (h : ∀ i, Vol (fromCols (X i) (singleCol f Y i)) 1) :
    Vol (fromRows (side f Y J) (free X J)) 1 := by
  have h₀ := (gathered f X Y h).transpose
  have h₁ : Vol (fromRows (shortBank f Y)ᵀ (blockDiagonal' X)ᵀ) 1 := by
    have he := h₀.reindex (Equiv.sumComm _ _) (Equiv.refl _)
    convert he using 1
    ext i j
    cases i <;> rfl
  have h₂ := (upper (one (I:=J)) h₁ 0).reindex (Equiv.sumAssoc J _ _) (Equiv.refl _)
  rw [one_mul] at h₂
  convert h₂ using 1
  ext i j
  rcases i with (i|i)|i <;> cases j <;> rfl

theorem sink_extra (h : ∀ i, Vol (fromCols (X i) (singleCol f Y i)) 1) :
    ∃ D : Matrix (J ⊕ I) (Σ i, B i) E, bypass Y J =
      (selector (incMain f J))ᵀ * side f Y J + D * free X J := by
  obtain ⟨C,hC⟩ := dormant f X Y h
  have hS : (selector (incMain f J) : Matrix _ _ E) =
      fromBlocks (1:Matrix J J E) 0 0 (selector (fun i : Subtype f => i.val)) := by
    ext i j
    cases i <;> cases j <;> simp [selector,incMain,one_apply]
  refine ⟨fromRows 0 Cᵀ,?_⟩
  rw [hS,bypass,side,free,fromRows_mul_fromCols,fromBlocks_transpose,
    Matrix.transpose_zero,Matrix.transpose_zero,Matrix.transpose_one,fromBlocks_multiply,hC]
  simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.one_mul,Matrix.mul_one,add_zero,zero_add]
  ext i j
  cases i <;> cases j <;> simp [add_comm]

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.sink_extra
