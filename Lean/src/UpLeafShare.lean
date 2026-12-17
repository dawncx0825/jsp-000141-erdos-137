import ScalarShare
namespace Erdos137.Up
open Erdos137.Scalar.Sink Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {Z : ℕ}

abbrev Leaves (J : Type) [Fintype J] (Z : ℕ) :=
  Fin Z ⊕ Fin (smallLeaves J Z)

def portion : Leaves J Z → ℝ
  | .inl _ => 1/((Z:ℝ)+1)
  | .inr _ => 1/(((Z:ℝ)+1)*smallLeaves J Z)

theorem portions (J : Type) [Fintype J] (Z : ℕ) :
    (∑ l : Leaves J Z, portion l) = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [portion,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact shares _ _ (by unfold smallLeaves; positivity)

theorem binary_portion {d : ℕ} (hd : 0 < d) (hz : Z+1 = 2^d) (l : Leaves J Z) :
    ∃ k : ℕ, 0 < k ∧ portion l = 1/(2:ℝ)^k := by
  have he : (Z:ℝ)+1 = 2^d := by exact_mod_cast hz
  cases l with
  | inl => exact ⟨d,hd,by rw [portion,he]⟩
  | inr =>
    refine ⟨d+Nat.clog 2 (Fintype.card J*(2*Z)),by omega,?_⟩
    rw [portion,he,pow_add,smallLeaves,Nat.cast_pow,Nat.cast_ofNat]

variable (b : J → ℕ) (hb : ∀ j, b j ≤ 2*Z)
def putLeaf {V : Type*} (z : V) (f : J → V) (i : Fin (smallLeaves J Z)) :=
  let e := Classical.choice (leaf_space Z b hb)
  Function.extend e (fun a => f a.1) (fun _ => z) i

theorem put_total {V : Type*} (z : V) (f : J → V) (F : V → ℝ) (hz : F z = 0) :
    (∑ i, F (putLeaf b hb z f i)) = ∑ j, (b j:ℝ)*F (f j) := by
  let e := Classical.choice (leaf_space Z b hb)
  refine (Fintype.sum_of_injective e e.injective (fun a => F (f a.1))
    (fun i => F (putLeaf b hb z f i)) ?_ ?_).symm.trans ?_
  · intro i hi
    unfold putLeaf
    rw [Function.extend_apply' (f:=⇑e) _ _ _ hi,hz]
  · intro a
    exact congrArg F (e.injective.extend_apply (fun x => f x.1) (fun _ => z) a).symm
  rw [Fintype.sum_sigma]
  simp

end
end Erdos137.Up
#print axioms Erdos137.Up.put_total
#print axioms Erdos137.Up.portions
#print axioms Erdos137.Up.binary_portion
