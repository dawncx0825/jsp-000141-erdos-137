import PricePhysical
import PriceSharpen

namespace Erdos137.Scalar.Frame
open Module NumberField Finset Matrix Sink Setting
open scoped Classical
noncomputable section
variable {E I : Type} [Field E] [Fintype I] {s k : ℕ} {m : I → ℕ}
  (A : ∀ i, Tube E s (m i) k) (R : (Fin s → E) ≃ₗ[E] (Fin s → E))
  (L : I → ℕ) (V U : Whole m k → ℕ) (M₀ : Fin s → ℕ) (f : ℕ → E)

def mainPiece (j : Fin s) (p : Fin s ⊕ Whole m k) :=
  Sum.elim (R.symm (Pi.single j 1)) (fun _ => 0) p

theorem principal_rows (hm : Monotone M₀)
    (h : letI := reading (position m k L) (pos_injective L) s
         let d := Sum.elim M₀ U
         ∃ x : Fin s ⊕ Whole m k → Whole m k → E,
           (∀ j, d j = 0 → x j = 0) ∧ (∀ j, 0 < d j → First j (inspectRow A R (x j))) ∧
           ∀ b, 0 < b → f b ≠ 0 ∧ ExactCut V d b (obsMatrix A R) (fun i => x i.val) ((f b)^2)) :
    let o := position m k L
    letI := reading o (pos_injective L) s
    let d := Sum.elim M₀ U
    ∃ (x : Fin s ⊕ Whole m k → Whole m k → E)
        (Z W : Fin s ⊕ Whole m k → Fin s ⊕ Whole m k → E),
      (∀ j a, ∑ i, x j i * basisRow A i a = Z j a + W j a) ∧
      (∀ j a, W j a ≠ 0 → o (part a) < o (part j)) ∧
      (∀ j, 0 < M₀ j → Z (.inl j) = mainPiece (m:=m) (k:=k) R j) ∧
      (∀ i, 0 < U i → Z (.inr i) = Pi.single (.inr i) 1) ∧
      (∀ j, d j = 0 → Z j = 0) ∧
      ∀ b, 0 < b → f b ≠ 0 ∧ ExactCut V d b (obsMatrix A R) (fun i => x i.val) ((f b)^2) := by
  let o := position m k L
  let _ := reading o (pos_injective L) s
  let d := Sum.elim M₀ U
  obtain ⟨x,hz,hf,he⟩ := h
  have hu : StrictMono (Sum.inl (β:=Whole m k) : Fin s → _) := by
    intro a b hab
    refine lt_of_not_ge ?_
    intro h
    rcases h.eq_or_lt with h|h
    · exact hab.ne (Sum.inl.inj h.symm)
    exact hab.not_gt (read_main o (pos_injective L) _ _ h)
  obtain ⟨y,hy,h₁,h₂,h₃⟩ := sharpen V d (obsMatrix A R) _ hu hm x (fun b => f b^2) hz
    (fun j hj => by rw [inspectRow_eq];exact hf j hj) (fun b hb => (he b hb).2)
  let z j := mergeAll A (y j)
  have hp (j) (hj : 0 < d j) := h₁ j hj
  simp_rw [inspectRow_eq] at hp h₂
  refine ⟨y,fun j => leadPart o j (z j),fun j => laterPart o j (z j),?_,?_,?_,?_,?_,
    fun b hb => ⟨(he b hb).1,h₃ b hb⟩⟩
  · intro j a
    rw [actual_merge]
    apply split_inspection R o (pos_injective L)
    by_cases hj : d j = 0
    · exact Or.inl (by simp [hy j hj])
    exact Or.inr (hp j (Nat.pos_of_ne_zero hj))
  · intro j a ha
    exact of_not_not fun hh => ha (ite_eq_right hh)
  · intro j hj
    have hmain : R (fun a => z (.inl j) (.inl a)) = Pi.single j 1 := by
      funext a
      rw [Pi.single_apply]
      exact h₂ j hj a
    have hz' := R.toEquiv.eq_symm_apply.mpr hmain
    funext a
    dsimp only
    rcases a with a|a
    · simp only [leadPart,part,Sum.elim_inl,ite_true]; exact congrFun hz' a
    · rw [leadPart,ite_eq_right ((pos_injective L).ne (by simp [part]))];rfl
  · exact fun i hi => scalar_lead R o (pos_injective L) _ i (hp _ hi)
  · intro j hj
    funext a
    simp [leadPart,z,hy j hj]

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.principal_rows
