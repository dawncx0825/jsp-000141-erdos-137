import Erdos137.LogMass
import Mathlib.NumberTheory.PrimeCounting

namespace Erdos137.Beal
open Real Finset

theorem log_primes (x : ℕ) (hx : x ≠ 0) (P : Finset ℕ) (hP : x.primeFactors ⊆ P) :
    log x = ∑ p ∈ P, (x.factorization p : ℝ)*log p := by
  rw [← sum_subset hP (f := fun p => (x.factorization p : ℝ)*log p) (by
    intro p _ h
    have hz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp h
    rw [hz, Nat.cast_zero, zero_mul])]
  have he : (∏ p ∈ x.primeFactors, p^x.factorization p) = x :=
    Nat.prod_factorization_pow_eq_self hx
  have hp (p : ℕ) (h : p ∈ x.primeFactors) :
      ((p:ℝ)^x.factorization p) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp h).1.ne_zero)
  have hr : (∏ p ∈ x.primeFactors, (p:ℝ)^x.factorization p) = (x:ℝ) := by
    exact_mod_cast he
  conv_lhs => rw [← hr, log_prod hp]
  simp only [log_pow]

theorem weightedExpansion (a m : ℕ) (ha : 1 ≤ a) (g : ℕ → ℝ) :
    (∑ i ∈ range (m+1), g i * log (a+i:ℕ)) =
      ∑ p ∈ (block a (m+1)).primeFactors,
        (∑ i ∈ range (m+1), g i * ((a+i).factorization p : ℝ))*log p := by
  let P := (block a (m+1)).primeFactors
  have hP (i : ℕ) (hi : i ∈ range (m+1)) : (a+i).primeFactors ⊆ P := by
    intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact hpr.mem_primeFactors (hd.trans (dvd_prod_of_mem (fun i => a+i) hi))
      (block_ne a (m+1) ha)
  simp only [sum_mul]
  rw [sum_comm (s := P)]
  apply sum_congr rfl
  intro i hi
  rw [log_primes (a+i) (by omega) P (hP i hi), mul_sum]
  simp only [mul_assoc]

theorem logTermLower (a m : ℕ) (ha : 1 ≤ a) (g : ℕ → ℝ)
    (hg : ∀ i ≤ m, 0 ≤ g i) :
    log a * (∑ i ∈ range (m+1), g i) ≤ ∑ i ∈ range (m+1), g i * log (a+i:ℕ) := by
  rw [mul_comm, sum_mul]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_add_right a i)))
    (hg _ (Nat.le_of_lt_succ (mem_range.mp hi)))

end Erdos137.Beal
