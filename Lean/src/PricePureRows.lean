import PriceCutGraph
import ScalarFrameOrder

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} (I : Sector)
  {K : Type} [Field K] [NumberField K] {α β : Type}
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (m : ℕ) [NeZero m] (Y : α → β → 𝓞 K) (δ : α ⊕ β → ℝ)

def rightPad {R : Type} [Zero R] (a : β → R) : α ⊕ β → R := Sum.elim (fun _ => 0) a

def gridTap := tapRows (L:=L) I m univ (pureMatrix Y) δ

theorem grid_diff {v : ℝ} (i : α) (h : v ≤ δ (.inl i)) :
    readsAt I (gridTap (L:=L) I m Y δ) v
      ((LinearMap.proj (.inl i)) - modForm m (rightPad (Y i))) := by
  have he : (LinearMap.proj (.inl i) : Form (ModO K m) (α ⊕ β)) - modForm m (rightPad (Y i)) =
      modForm m (pureMatrix Y (.inl i)) := by
    apply LinearMap.ext
    intro x
    change x (.inl i) - ∑ j, modO m (rightPad (Y i) j) * x j =
      ∑ j, modO m (pureMatrix Y (.inl i) j) * x j
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [rightPad,pureMatrix,Matrix.one_apply,ite_mul,sub_eq_add_neg]
  rw [he]
  exact reads_row I m univ (pureMatrix Y) δ (mem_univ _) h

theorem grid_identity (i : β) :
    pureMatrix Y (.inr i) = rightPad (Pi.single i (1:𝓞 K)) := by
  funext j
  cases j with
  | inl k => rfl
  | inr k =>
    change (1 : Matrix β β (𝓞 K)) i k = (Pi.single i (1:𝓞 K) : β → 𝓞 K) k
    by_cases h : i = k <;> simp [Matrix.one_apply,h,eq_comm]

theorem grid_read {p : Nat.Primes} {b : Budget p} {v : ℝ} (hv : 0 ≤ v)
    (Z : β → 𝓞 K) (hz : ∀ i, Z i ≠ 0 → v ≤ δ (.inr i)) :
    readsAt I (gridTap (L:=L) I (p.val^b.n) Y δ) v (modForm _ (rightPad Z)) := by
  let B := fun i => pureMatrix Y (.inr i)
  have he (j : α ⊕ β) : rightPad Z j = ∑ i, Z i * B i j := by
    cases j with
    | inl k => simp [B,grid_identity,rightPad]
    | inr k =>
      simp only [B,grid_identity,rightPad,Sum.elim_inr]
      rw [sum_eq_single k]
      · simp
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi.symm,mul_zero]
      · simp
  rw [funext he,← mix_mod (b:=b)]
  refine reads_sum I _ hv _ (fun i => modO _ (Z i)) ?_
  intro i hi
  exact reads_row I _ univ (pureMatrix Y) δ (mem_univ (Sum.inr i : α ⊕ β))
    (hz i fun h => hi (by rw [h,map_zero]))

end
end Erdos137.Price
#print axioms Erdos137.Price.grid_read
