import PriceVol

namespace Erdos137.Scalar.Frame.Stage
open Module NumberField Finset Matrix Sink Setting Chain
open scoped Classical
noncomputable section
variable {E S C X : Type} [Field E] [NumberField E] {N m d : ℕ}
    {T D : ℕ → Request S C X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {A : Chain E (Space E N) (S × ℕ)}
    (P : Stage A T D B hb m d) (l : ℕ) (s : S) (a : Piece E (2*N)) (h : ℕ)

theorem split_position (i : Fin (P.exitList l s a).length) :
    i = P.center l s a ∨ ∃ j, P.shift l s a j = i := by
  have hi := i.isLt.trans_eq (P.exit_len l s a)
  rcases lt_trichotomy i.val P.xs.length with h|h|h
  · exact Or.inr ⟨⟨i.val, by rw [List.length_append]; omega⟩,
      Fin.ext (by simp only [shift,ite_eq_left h])⟩
  · exact Or.inl (Fin.ext h)
  refine Or.inr ⟨⟨i.val-1,by omega⟩,Fin.ext ?_⟩
  simp only [shift]
  split <;> omega

theorem lane_unique (b c : Fin (P.xs++P.ys).length) (i j : Fin (2*N+1))
    (he : P.lane b i = P.lane c j) : b = c ∧ i = j := by
  have hx := congrArg Fin.val he
  change b.val*(2*N+1)+i.val = c.val*(2*N+1)+j.val at hx
  rcases lt_trichotomy b.val c.val with ht|ht|ht
  · have hk := Nat.mul_le_mul_right (2*N+1) (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at hk
    omega
  · rw [ht] at hx; exact ⟨Fin.ext ht,Fin.ext (by omega)⟩
  have hk := Nat.mul_le_mul_right (2*N+1) (Nat.succ_le_of_lt ht)
  rw [Nat.succ_mul] at hk
  omega

abbrev ActiveAux (D : ℕ → Request S C X) (m : ℕ) (s : S) (h : ℕ) :=
  Live (fun j : Fin m => (D j).orderAt s) h

variable (cov : ∀ j : ActiveAux D m s h,
    ∃ b i, P.lane b i = j.val)

theorem indexed_ports :
    (∀ j : ActiveAux D m s h, ∃ b i, P.lane b i = j.val) →
    ∃ e : Live a.q h ⊕ ActiveAux D m s h ≃ Live (portOrder (P.exitList l s a)) h,
      (∀ i, (e (.inl i)).val = toLex (P.center l s a,i.val)) ∧
      ∀ j, ∃ b i, P.lane b i = j.val ∧ (e (.inr j)).val = toLex (P.shift l s a b,i) := by
  intro hcov
  choose b i he using hcov
  let g : Live a.q h ⊕ ActiveAux D m s h → Live (portOrder (P.exitList l s a)) h
    | .inl j => ⟨toLex (P.center l s a,j.val),by rw [P.center_order]; exact j.property⟩
    | .inr j => ⟨toLex (P.shift l s a (b j),i j),by
        rw [P.shift_order,he];exact j.property⟩
  have hn (j) : P.shift l s a j ≠ P.center l s a := by
    intro hx
    have := congrArg Fin.val hx
    simp only [shift,center] at this
    split at this <;> omega
  have hi : Function.Injective g := by
    rintro (u|u) (v|v) hh
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z => (ofLex z.val).2) hh))
    · exact (hn _ (congrArg (fun z => (ofLex z.val).1) hh.symm)).elim
    · exact (hn _ (congrArg (fun z => (ofLex z.val).1) hh)).elim
    · have hk : P.shift l s a (b u) = P.shift l s a (b v) :=
        congrArg (fun z => (ofLex z.val).1) hh
      have hb : b u = b v := by
        have h₀ := congrArg Fin.val hk
        simp only [shift] at h₀
        split at h₀ <;> split at h₀ <;> omega
      have h₁ : i u = i v := congrArg (fun z => (ofLex z.val).2) hh
      apply congrArg Sum.inr
      apply Subtype.ext
      rw [← he u,← he v,hb,h₁]
  have hs : Function.Surjective g := by
    intro j
    have hu := j.property
    obtain ⟨⟨d,t⟩,hj⟩ := toLex.surjective j.val
    rw [← hj] at hu
    rcases P.split_position l s a d with rfl|⟨k,rfl⟩
    · rw [P.center_order] at hu
      exact ⟨.inl ⟨t,hu⟩,Subtype.ext hj⟩
    rw [P.shift_order] at hu
    let v : ActiveAux D m s h := ⟨P.lane k t,hu⟩
    obtain ⟨h₁,h₂⟩ := P.lane_unique (b v) k (i v) t (he v)
    refine ⟨.inr v,Subtype.ext ?_⟩
    change toLex (P.shift l s a (b v),i v) = _
    rw [h₁,h₂,hj]
  exact ⟨Equiv.ofBijective g ⟨hi,hs⟩,fun _ => rfl,fun j => ⟨b j,i j,he j,rfl⟩⟩

end
end Erdos137.Scalar.Frame.Stage
#print axioms Erdos137.Scalar.Frame.Stage.indexed_ports
