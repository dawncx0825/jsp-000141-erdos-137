import ScalarCost

/- Pointwise archimedean charges of all scalar comparisons. Use
truncated subtraction on natural orders to express the positive parts.
Coherent labels exclude all core-core charges. -/
namespace Erdos137.Scalar.Sink
open Finset
noncomputable section
variable {S J X : Type}

def cross (a b c d : ℕ) := (a-b)*(d-c)+(b-a)*(c-d)

theorem cross_zero {a b c d : ℕ} (h : (a ≤ b ∧ c ≤ d) ∨ (b ≤ a ∧ d ≤ c)) :
    cross a b c d = 0 := by
  rcases h with ⟨h,l⟩|⟨h,l⟩ <;> simp [cross,Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le l]

theorem cross_id (a b c d : ℕ) : min a b * min c d + max a b * max c d =
    a*c + b*d + cross a b c d := by
  rcases le_total a b with h|h <;> rcases le_total c d with k|k
  · rw [min_eq_left h,max_eq_right h,min_eq_left k,max_eq_right k,cross_zero (.inl ⟨h,k⟩),add_zero]
  · rw [min_eq_left h,max_eq_right h,min_eq_right k,max_eq_left k,cross,
      Nat.sub_eq_zero_of_le h,zero_mul,zero_add]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le k
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    ring
  · rw [min_eq_right h,max_eq_left h,min_eq_left k,max_eq_right k,cross,
      Nat.sub_eq_zero_of_le h,zero_mul,add_zero]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le k
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    ring
  · rw [min_eq_right h,max_eq_left h,min_eq_right k,max_eq_left k,
      cross_zero (.inr ⟨h,k⟩),add_zero,add_comm]

def edge (f g : S ⊕ X → ℕ) (s z : S ⊕ X) := cross (f s) (g s) (f z) (g z)

namespace Phase
variable (P : Phase S J X)
def charge (w k : ℕ) (s z : S ⊕ X) :=
  ∑ i ∈ range k, edge (P.current w i) (P.fresh w i) s z

def Match (s z : S) : Prop :=
  P.b (P.tag s) < P.a (P.tag s) → P.b (P.tag z) < P.a (P.tag z) → P.high s = P.high z

theorem core_zero (w k : ℕ) (s z : S) (hc : P.Match s z) :
    P.charge w k (.inl s) (.inl z) = 0 := by
  refine sum_eq_zero (fun i _ => cross_zero ?_)
  exact same_sign _ _ _ _ _ _ w i (P.le (P.tag s)) (P.le (P.tag z)) hc

theorem out_zero (w k : ℕ) (x y : X) : P.charge w k (.inr x) (.inr y) = 0 :=
  sum_eq_zero fun i _ => cross_zero (.inl ⟨P.outside w i x,P.outside w i y⟩)

theorem mixed (w k : ℕ) (s : S) (x : X) :
    P.charge w k (.inl s) (.inr x) ≤ (∑ i ∈ range k, P.excess w i s)*P.D P.a x := by
  rw [charge,Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [edge,cross,Nat.sub_eq_zero_of_le (P.outside w i x),mul_zero,add_zero]
  have he : P.current w i (.inl s) - P.fresh w i (.inl s) = P.excess w i s :=
    (compare _ _ _ _ _ (P.le (P.tag s))).2.2.1
  rw [he]
  exact Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans (P.mono
    (show P.packet w i ≤ P.a from fun j =>
      let hs := line_step _ _ w i (P.le j)
      hs.2.1.trans hs.2.2.1) x))
end Phase

namespace Flow
variable (P : Flow S J X)
def edges (w k : ℕ) (s z : S ⊕ X) := P.charge w k s z + P.lower.charge w k s z

theorem core_zero (w k : ℕ) (s z : S) (hc : P.Match s z) :
    P.edges w k (.inl s) (.inl z) = 0 := by
  rw [edges,P.toPhase.core_zero w k s z hc,P.lower.core_zero w k s z (fun _ _ => rfl)]

theorem out_zero (w k : ℕ) (x y : X) : P.edges w k (.inr x) (.inr y) = 0 := by
  rw [edges,P.toPhase.out_zero,P.lower.out_zero]

theorem mixed (w k : ℕ) (s : S) (x : X) : P.edges w k (.inl s) (.inr x) ≤
    (P.a (P.tag s)-P.base (P.tag s))*P.D P.a x := by
  have h := Nat.add_le_add (P.toPhase.mixed w k s x)
    ((P.lower.mixed w k s x).trans (Nat.mul_le_mul_left _ (P.mono P.le x)))
  rw [← Nat.add_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (P.total_drop w k s))

end Flow
end
end Erdos137.Scalar.Sink
