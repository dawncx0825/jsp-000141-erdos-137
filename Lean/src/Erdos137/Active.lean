import Erdos137.Loss
import Erdos137.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial

namespace Erdos137
open Finset

/-- Select a single index for each rational prime, ties allowed. -/
theorem existsPeaks (a m : ℕ) : ∃ j : ℕ → ℕ, ∀ p, j p ≤ m ∧
    ∀ i ≤ m, (a+i).factorization p ≤ (a+j p).factorization p := by
  have h : ∀ p : ℕ, ∃ y ∈ range (m+1), ∀ i ∈ range (m+1),
      (a+i).factorization p ≤ (a+y).factorization p :=
    fun p => exists_max_image (range (m+1)) (fun i => (a+i).factorization p)
      ⟨0, mem_range.mpr (by omega)⟩
  choose j hj ht using h
  exact ⟨j, fun p => ⟨Nat.le_of_lt_succ (mem_range.mp (hj p)),
    fun i hi => ht p i (mem_range.mpr (Nat.lt_succ_of_le hi))⟩⟩

def activeExp (a : ℕ) (j : ℕ → ℕ) (p : ℕ) :=
  let e := (a+j p).factorization p
  if 2 ≤ e then e else 0

theorem block_ne (a k : ℕ) (ha : 1 ≤ a) : block a k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => by omega

theorem localLoss (a m p : ℕ) (ha : 1 ≤ a) (hp : p.Prime)
    (powful : Powerful (block a (m+1))) (j : ℕ → ℕ)
    (hj : j p ≤ m) (hmax : ∀ i ≤ m, (a+i).factorization p ≤ (a+j p).factorization p) :
    (block a (m+1)).factorization p ≤
      m.factorial.factorization p + (primorial m).factorization p + activeExp a j p := by
  have hr := omitted_mass a p m (j p) hp hj hmax
  have he : (block a (m+1)).factorization p ≤
      m.factorial.factorization p + (a+j p).factorization p := by
    unfold block
    rw [Nat.factorization_prod_apply (fun i _ => by omega : ∀ i ∈ range (m+1), a+i ≠ 0)]
    have hsplit : (∑ i ∈ range (m+1), (a+i).factorization p) =
        (∑ i ∈ range (m+1), if i = j p then 0 else (a+i).factorization p) +
        (∑ i ∈ range (m+1), if i = j p then (a+i).factorization p else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split <;> simp
    rw [hsplit, sum_ite_eq' _ (j p), ite_eq_left (mem_range.mpr (by omega))]
    omega
  unfold activeExp
  dsimp only
  split
  · omega
  by_cases h : p ≤ m
  · have := hp.factorization_pos_of_dvd (primorial_pos m).ne' (hp.dvd_primorial_iff.mpr h)
    omega
  have hz : m.factorial.factorization p = 0 := Nat.factorization_factorial_eq_zero_of_lt (by omega)
  by_cases hzero : (block a (m+1)).factorization p = 0
  · omega
  have hn := block_ne a (m+1) ha
  have hd := Nat.dvd_of_factorization_pos hzero
  have := (hp.pow_dvd_iff_le_factorization hn).mp (powful p (hp.mem_primeFactors hd hn))
  omega

def activeProduct (a m : ℕ) (j : ℕ → ℕ) :=
  ∏ p ∈ (block a (m+1)).primeFactors, p ^ activeExp a j p

theorem active_pos (a m : ℕ) (j : ℕ → ℕ) : 0 < activeProduct a m j :=
  prod_pos fun _ hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _

theorem activeMass (a m : ℕ) (ha : 1 ≤ a) (powful : Powerful (block a (m+1)))
    (j : ℕ → ℕ) (hmax : ∀ p, j p ≤ m ∧
      ∀ i ≤ m, (a+i).factorization p ≤ (a+j p).factorization p) :
    block a (m+1) ∣ m.factorial * primorial m * activeProduct a m j := by
  have h1 := Nat.factorial_ne_zero m
  have h2 := (primorial_pos m).ne'
  have h3 := (active_pos a m j).ne'
  apply (Nat.factorization_le_iff_dvd (block_ne _ _ ha) (mul_ne_zero (mul_ne_zero h1 h2) h3)).mp
  intro p
  by_cases h : (block a (m+1)).factorization p = 0
  · rw [h]; exact Nat.zero_le _
  have hm : p ∈ (block a (m+1)).primeFactors := Finsupp.mem_support_iff.mpr h
  have hp := (Nat.mem_primeFactors.mp hm).1
  have hd : p ^ activeExp a j p ∣ activeProduct a m j :=
    dvd_prod_of_mem (fun q => q ^ activeExp a j q) hm
  have hu := (hp.pow_dvd_iff_le_factorization h3).mp hd
  rw [Nat.factorization_mul (mul_ne_zero h1 h2) h3, Nat.factorization_mul h1 h2,
    Finsupp.add_apply, Finsupp.add_apply]
  exact (localLoss a m p ha hp powful j (hmax p).1 (hmax p).2).trans (Nat.add_le_add le_rfl hu)

/-- The primes assigned to any one index cost at most the term at that index. -/
theorem fiberDvd (a m i : ℕ) (ha : 1 ≤ a) (j : ℕ → ℕ) :
    (∏ p ∈ (block a (m+1)).primeFactors with j p = i, p ^ activeExp a j p) ∣ a+i := by
  let s := (block a (m+1)).primeFactors.filter fun p => j p = i
  have hn : ∀ p ∈ s, p ^ activeExp a j p ≠ 0 :=
    fun p hp => pow_ne_zero _ (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.ne_zero
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hn) (by omega : a+i ≠ 0)).mp
  intro p
  rw [Nat.factorization_prod_apply hn]
  have hz : ∀ q ∈ s, q ≠ p → (q ^ activeExp a j q).factorization p = 0 := by
    intro q hq hne
    have hq' := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
    simp [Nat.factorization_pow, hq'.factorization, Ne.symm hne]
  by_cases hp : p ∈ s
  · rw [sum_eq_single_of_mem p hp hz]
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    have hpr := (Nat.mem_primeFactors.mp hp').1
    rw [hpr.factorization_pow, Finsupp.single_eq_same]
    unfold activeExp
    rw [he]
    simp only
    split <;> omega
  · rw [sum_eq_zero (fun q hq => hz q hq (by rintro rfl; exact hp hq))]
    exact Nat.zero_le _

end Erdos137
