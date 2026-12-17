import PriceNetEntry
import PriceCableAction
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Sink Finset
open scoped Classical
noncomputable section
variable {E I X K : Type} [Field E] [LinearOrder I] [Fintype I] [Fintype K] [DecidableEq K]
    {S C : I → Type} {T D : ∀ i, Request (S i) (C i) X} {w k : ℕ}
    (L : ∀ i, Lane E (T i) (D i) w k) (s : ∀ i, S i ⊕ X) (h : ℕ)
    (m : K → ℕ) (M : Matrix I (K ⊕ I) E)

def cable : Matrix (I × Fin (6*k+3)) (K ⊕ (I × Fin (6*k+3))) E :=
  of fun p =>
    let u := (L p.1).send (Pi.single p.2 1)
    Sum.elim (fun j => u.1.2 * M p.1 (.inl j)) (fun t =>
      (L t.1).receive ((if p.1=t.1 then u.1.1 else 0),
        u.1.2 * M p.1 (.inr t.1),(if p.1=t.1 then u.2 else 0)) t.2)

def cableSub := (cable L M).submatrix
    (fun i : A T w k s h ⊕ C₁ D w k s h => (sourceIndex T D w k s h i).val)
    (fun j : B T w k s h ⊕ Live m h ⊕ D₁ D w k s h => (outputIndex T D w k s h m j).val)

def clip := M.submatrix id (Sum.map (fun j : Live m h => j.val) id)

set_option maxHeartbeats 1600000 in
theorem as_net : cableSub L s h m M = expanded L s h (clip h m M) := by
  ext a b
  rcases a with ⟨i,a⟩|⟨i,a⟩ <;> rcases b with ⟨j,b⟩|b|⟨j,b⟩
  · change cable L M (i,start k (.inl a.val)) (.inr (j,finish k (.inl b.val))) =
      blockDiagonal' (fun i => leftGate (L i) (s i) h) ⟨i,a⟩ ⟨j,b⟩
    simp only [cable,of_apply,Sum.elim_inr,send_left,receive_early]
    by_cases h : i = j
    · subst j; rw [blockDiagonal'_apply_eq,if_pos rfl];rfl
    · rw [blockDiagonal'_apply_ne _ _ _ h,if_neg h];rfl
  · unfold expanded
    rw [net_main]
    change cable L M (i,start k (.inl a.val)) (.inl b.val) = _
    simp only [cable,of_apply,Sum.elim_inl,send_left]
    rfl
  · unfold expanded
    rw [net_late]
    change cable L M (i,start k (.inl a.val)) (.inr (j,finish k (.inr b.val))) = _
    simp only [cable,of_apply,Sum.elim_inr,send_left,ite_self,receive_gate]
    rfl
  · change cable L M (i,start k (.inr a.val)) (.inr (j,finish k (.inl b.val))) = 0
    simp only [cable,of_apply,Sum.elim_inr,send_right,receive_early,ite_self,Pi.zero_apply]
  · change cable L M (i,start k (.inr a.val)) (.inl b.val) = 0
    simp only [cable,of_apply,Sum.elim_inl,send_right,zero_mul]
  · change cable L M (i,start k (.inr a.val)) (.inr (j,finish k (.inr b.val))) =
      blockDiagonal' (fun i => rightGate (L i) (s i) h) ⟨j,b⟩ ⟨i,a⟩
    simp only [cable,of_apply,Sum.elim_inr,send_right,ite_self,zero_mul]
    by_cases he : i = j
    · subst j; rw [blockDiagonal'_apply_eq,if_pos rfl,receive_free];rfl
    · rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm he),if_neg he,receive_gate,zero_mul]

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.as_net
