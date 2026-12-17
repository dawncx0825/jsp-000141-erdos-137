import PriceBank
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Finset
open scoped Classical
noncomputable section
variable {E I : Type} [Field E] [LinearOrder I] [Fintype I] {A B : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  (f : I → Prop) [DecidablePred f] (X : ∀ i, Matrix (A i) (B i) E)
  (Y : ∀ i, A i → E)

theorem dormant_col (h : ∀ i, Vol (fromCols (X i) (singleCol f Y i)) 1)
    (i : I) (hi : ¬ f i) : ∃ c : B i → E, (X i) *ᵥ c = Y i := by
  let e : B i ≃ B i ⊕ Opt (f i) := {
    toFun := Sum.inl
    invFun := Sum.elim id (fun t => (hi t.property).elim)
    left_inv := fun _ => rfl
    right_inv := by rintro (j|t); rfl;exact (hi t.property).elim }
  have hx : Vol (X i) 1 := (h i).reindex (Equiv.refl _) e
  obtain ⟨D,hd,_⟩ := hx.inverse
  refine ⟨D *ᵥ Y i,?_⟩
  rw [mulVec_mulVec,hd,one_mulVec]

theorem dormant (h : ∀ i, Vol (fromCols (X i) (singleCol f Y i)) 1) :
    ∃ C : Matrix (Σ i, B i) I E, bank Y = blockDiagonal' X * C +
      shortBank f Y * selector (fun i : Subtype f => i.val) := by
  choose c hc using fun i => show ∃ c : B i → E, (X i) *ᵥ c = if f i then 0 else Y i by
    by_cases hi : f i
    · rw [ite_eq_left hi]; exact ⟨0,mulVec_zero _⟩
    · rw [ite_eq_right hi];exact dormant_col f X Y h i hi
  refine ⟨bank c,?_⟩
  ext ⟨i,a⟩ j
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_sigma,
    sum_eq_single i]
  · simp only [blockDiagonal'_apply_eq,bank,of_apply,shortBank,submatrix_apply,id_eq,
      selector]
    by_cases hj : f j
    · rw [sum_eq_single (⟨j,hj⟩ : Subtype f)]
      · by_cases he : i = j
        · subst j
          have h₁ := congrFun (hc i) a
          rw [ite_eq_left hj] at h₁
          simpa [mulVec,dotProduct] using congrArg (· + Y i a) h₁.symm
        simp [he]
      · intro k _ hk
        rw [ite_eq_right (show k.val ≠ j from fun he => hk (Subtype.ext he)),mul_zero]
      · simp
    · have h₀ (k : Subtype f) : k.val ≠ j := fun h => hj (h ▸ k.property)
      simp only [ite_eq_right (h₀ _),mul_zero,sum_const_zero,add_zero]
      by_cases he : i = j
      · subst j
        have h₁ := congrFun (hc i) a
        rw [ite_eq_right hj] at h₁
        simpa [mulVec,dotProduct] using h₁.symm
      simp [he]
  · intro b _ hb
    exact sum_eq_zero fun c _ => by rw [blockDiagonal'_apply_ne _ _ _ hb.symm,zero_mul]
  · simp

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.dormant
