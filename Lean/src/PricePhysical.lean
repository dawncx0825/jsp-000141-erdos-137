import PriceTail

namespace Erdos137.Scalar.Frame
open Module NumberField Finset Matrix Sink Setting
open scoped Classical
noncomputable section
variable {E I : Type} [Field E] [Fintype I] {s k : ℕ} {m : I → ℕ}
  (A : ∀ i, Tube E s (m i) k) (R : (Fin s → E) ≃ₗ[E] (Fin s → E))
  (L : I → ℕ) (V U : Whole m k → ℕ) (M₀ : Fin s → ℕ)

theorem actual_merge (x : Whole m k → E) (j : Fin s ⊕ Whole m k) :
    (∑ i, x i * basisRow A i j) = mergeAll A x j := by
  have hx : (∑ i, x i • atom (A:=fun i => Panel (m i) k) (E:=E) i.1 i.2) = x := by
    funext i
    rw [Finset.sum_apply,sum_eq_single i]
    · simp [atom]
    · intro j _ hj
      simp [atom,Pi.single_eq_of_ne hj.symm]
    simp
  conv_rhs => rw [← hx,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,basisRow]

theorem physical (h : pricedRoute A R L V U M₀) :
    let o := position m k L
    letI := reading o (pos_injective L) s
    let d := Sum.elim M₀ U
    ∃ (x : Fin s ⊕ Whole m k → Whole m k → E) (f : ℕ → E)
        (Z W : Fin s ⊕ Whole m k → Fin s ⊕ Whole m k → E),
      (∀ j a, ∑ i, x j i * basisRow A i a = Z j a + W j a) ∧
      (∀ j a, W j a ≠ 0 → o (part a) < o (part j)) ∧
      (∀ j a, Z j a ≠ 0 → part a = part j) ∧
      (∀ i, 0 < U i → Z (.inr i) = Pi.single (.inr i) 1) ∧
      (∀ j, d j = 0 → Z j = 0) ∧
      (∀ j, 0 < d j → First j (inspectRow A R (x j))) ∧
      ∀ b, 0 < b → f b ≠ 0 ∧ ExactCut V d b (obsMatrix A R) (fun i => x i.val) ((f b)^2) := by
  let o := position m k L
  letI := reading o (pos_injective L) s
  obtain ⟨x,f,hz,hf,he⟩ := h
  let y j := mergeAll A (x j)
  refine ⟨x,f,fun j => leadPart o j (y j),fun j => laterPart o j (y j),?_,?_,?_,?_,?_,hf,he⟩
  · intro j a
    rw [actual_merge]
    apply split_inspection R o (pos_injective L)
    by_cases hj : Sum.elim M₀ U j = 0
    · exact Or.inl (by simp [y,hz j hj])
    exact Or.inr (hf j (Nat.pos_of_ne_zero hj))
  · intro j a ha
    exact of_not_not fun hh => ha (ite_eq_right hh)
  · intro j a ha
    exact pos_injective L (of_not_not fun hh => ha (ite_eq_right hh))
  · exact fun i hi => scalar_lead R o (pos_injective L) _ i (hf _ hi)
  · intro j hj
    funext a
    simp [leadPart,y,hz j hj]

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.physical
