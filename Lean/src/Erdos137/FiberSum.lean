import Erdos137.LogMass

open Finset

namespace Erdos137.Beal

/-- Weighting each assigned prime by its index costs at most the total
missing mass times the common upper bound for the weights. -/
theorem weightedMass (a m : ℕ) (ha : 1 ≤ a) (j : ℕ → ℕ) (hj : ∀ p, j p ≤ m)
    (b : ℕ → ℝ) (C H W : ℝ) (hC : 0 ≤ C) (hb : ∀ i ≤ m, b i ≤ C)
    (hH : H = Real.log (a+m : ℕ))
    (hW : ((m+1 : ℕ) : ℝ) * H - W ≤
      ∑ p ∈ (block a (m+1)).primeFactors, primeMass a j p) :
    H * (∑ i ∈ Finset.range (m+1), b i) - C * W ≤
      ∑ p ∈ (block a (m+1)).primeFactors, primeMass a j p * b (j p) := by
  let P := (block a (m+1)).primeFactors
  let A := fun i : ℕ => ∑ p ∈ P with j p = i, primeMass a j p
  have hmap : ∀ p ∈ P, j p ∈ range (m+1) :=
    fun p _ => mem_range.mpr (Nat.lt_succ_of_le (hj p))
  have hsum : (∑ i ∈ range (m+1), A i) = ∑ p ∈ P, primeMass a j p :=
    sum_fiberwise_of_maps_to hmap (primeMass a j)
  have hweighted : (∑ i ∈ range (m+1), A i * b i) =
      ∑ p ∈ P, primeMass a j p * b (j p) := by
    rw [← sum_fiberwise_of_maps_to hmap (fun p => primeMass a j p * b (j p))]
    apply sum_congr rfl
    intro i _
    unfold A
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [(mem_filter.mp hp).2]
  have hloss : (∑ i ∈ range (m+1), (H - A i)) ≤ W := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hsum]
    exact sub_le_comm.mp hW
  have hle : (∑ i ∈ range (m+1), (H - A i) * b i) ≤ W * C := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hloss hC)
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have him := Nat.le_of_lt_succ (mem_range.mp hi)
    have hAi : A i ≤ H := hH.symm ▸ logFiber a m i ha him j
    exact mul_le_mul_of_nonneg_left (hb i him) (sub_nonneg.mpr hAi)
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hweighted] at hle
  change _ ≤ ∑ p ∈ P, primeMass a j p * b (j p)
  linarith only [hle]

end Erdos137.Beal
