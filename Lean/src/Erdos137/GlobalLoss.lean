import Erdos137.LogPrimes
import Erdos137.PeakLoss
import Erdos137.Flags

namespace Erdos137.Beal
open Finset Real

/-- A nonnegative loss allowance for each prime up to m, with the
active and inactive inequalities checked at all admissible peaks. -/
def ValidLoss (m : ℕ) (g D : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ m → 0 ≤ D p ∧ ∀ J ≤ m,
    (∑ i ∈ range (m+1), g i * ((gap J i).factorization p : ℝ)) ≤ D p ∧
    (m+1 < p^2 → (∑ i ∈ range (m+1), if i%p = J%p then g i else 0) ≤ D p)

theorem globalLoss (a m : ℕ) (ha : 1 ≤ a) (h : Powerful (block a (m+1)))
    (j : ℕ → ℕ) (hj : ∀ p, j p ≤ m ∧ ∀ i ≤ m,
      (a+i).factorization p ≤ (a+j p).factorization p)
    (g D : ℕ → ℝ) (hg : ∀ i ≤ m, 0 ≤ g i) (hv : ValidLoss m g D) :
    log a * (∑ i ∈ range (m+1), g i) - (∑ p ∈ Nat.primesLE m, D p*log p) ≤
      ∑ p ∈ (block a (m+1)).primeFactors, primeMass a j p * g (j p) := by
  let P := (block a (m+1)).primeFactors
  let F := fun p : ℕ => if p ≤ m then D p*log p else 0
  have hsum : (∑ p ∈ P, F p) ≤ ∑ p ∈ Nat.primesLE m, D p*log p := by
    unfold F
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hm,hl⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hl,(Nat.mem_primeFactors.mp hm).1⟩
    · intro p hp _
      obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
      exact mul_nonneg (hv p hp hl).1 (log_nonneg (by exact_mod_cast hp.one_lt.le))
  apply sub_le_iff_le_add.mpr
  refine (logTermLower a m ha g hg).trans ?_
  rw [weightedExpansion a m ha g]
  refine le_trans ?_ (add_le_add le_rfl hsum)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have hd : 0 ≤ if p ≤ m then D p else 0 := by
    split
    · exact (hv p hpr (by assumption)).1
    · exact le_rfl
  have hgap : (∑ i ∈ range (m+1), g i * ((gap (j p) i).factorization p : ℝ)) ≤
      if p ≤ m then D p else 0 := by
    split
    · exact ((hv p hpr (by assumption)).2 (j p) (hj p).1).1
    · have hJ := (hj p).1
      have ht := hpr.one_lt
      apply le_of_eq
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      have hlt : gap (j p) i < p := by unfold gap; split <;> omega
      rw [Nat.factorization_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  have hh := peakLoss a m p (j p) ha hpr (hj p).1 (hj p).2 h g hg _ hd hgap
    (fun h1 h2 => by rw [ite_eq_left h2]; exact ((hv p hpr h2).2 (j p) (hj p).1).2 h1)
  refine le_trans (mul_le_mul_of_nonneg_right hh
    (log_nonneg (by exact_mod_cast hpr.one_lt.le))) ?_
  unfold primeMass activeExp F
  dsimp only
  push_cast
  split_ifs <;> exact le_of_eq (by ring)

end Erdos137.Beal
