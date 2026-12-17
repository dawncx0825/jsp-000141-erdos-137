import Erdos137.Weights

open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Classical BigOperators
namespace Erdos137.Beal
variable (K : Type) [Field K] [NumberField K]

theorem finiteAbove (s : Finset ℕ) :
    {v : FinPlace K | v.resPrime.val ∈ s}.Finite := by
  have h := s.finite_toSet.biUnion (fun p _ => FinPlace.finite_resPrime K p)
  exact h.subset (by
    intro v hv
    exact Set.mem_iUnion.mpr ⟨v.resPrime.val, Set.mem_iUnion.mpr ⟨hv,rfl⟩⟩)

noncomputable def above (s : Finset ℕ) : Finset (FinPlace K) :=
  (finiteAbove K s).toFinset

@[simp] theorem memAbove (v : FinPlace K) (s : Finset ℕ) :
    v ∈ above K s ↔ v.resPrime.val ∈ s := by simp [above]

theorem liftSum (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℝ) :
    (∑ v ∈ above K s, v.place.weight * f v.resPrime.val) = ∑ p ∈ s, f p := by
  let g : Nat.Primes → ℝ := fun p => if p.val ∈ s then f p.val else 0
  let T : Finset Nat.Primes := s.subtype Nat.Prime
  have hg : Function.support g ⊆ (T : Set Nat.Primes) := by
    intro p hp
    have hv : p.val ∈ s := of_not_not fun h => hp (ite_eq_right h)
    exact (Finset.mem_subtype (p := Nat.Prime) (s := s) (a := ⟨p.val,p.property⟩)).mpr hv
  have eq := weightedPrimes K g (T.finite_toSet.subset hg)
  rw [finsum_eq_sum_of_support_subset g hg,
    finsum_eq_sum_of_support_subset _ (s := above K s)] at eq
  · calc
      _ = ∑ v ∈ above K s, v.place.weight * g v.resPrime := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [memAbove] at hv
        simp [g, hv]
      _ = ∑ p ∈ T, g p := eq
      _ = ∑ p ∈ T, f p.val := by
        apply Finset.sum_congr rfl
        intro p hp
        have hpm : p.val ∈ s := (Finset.mem_subtype (p := Nat.Prime) (s := s) (a := ⟨p.val,p.property⟩)).mp hp
        exact ite_eq_left hpm
      _ = ∑ p ∈ s, f p := by
        conv_rhs => rw [← Finset.subtype_map_of_mem hs, Finset.sum_map]
        rfl
  · intro v hv
    change v ∈ above K s
    rw [memAbove]
    by_contra hn
    apply hv
    simp [g, hn]

end Erdos137.Beal
