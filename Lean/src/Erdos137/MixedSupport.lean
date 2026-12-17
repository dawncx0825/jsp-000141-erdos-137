import Erdos137.HeightCoeffs

namespace Erdos137.Mixed
open Real Finset

def adj (n : ℕ) := (n-1)*(n+1)

def support (n : ℕ) := insert 2 (insert 3 (n.primeFactors ∪ (adj n).primeFactors))

theorem support_center (n : ℕ) : n.primeFactors ⊆ support n := by
  intro p hp
  exact mem_insert_of_mem <| mem_insert_of_mem <| mem_union_left _ hp

theorem prime_support (n p : ℕ) (hp : p ∈ support n) : p.Prime := by
  simp only [support,mem_insert,mem_union] at hp
  rcases hp with rfl | rfl | h | h
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact (Nat.mem_primeFactors.mp h).1
  · exact (Nat.mem_primeFactors.mp h).1

theorem three_adj (n : ℕ) (hn : 1 < n) (h3 : n.factorization 3 = 0) :
    1 ≤ (adj n).factorization 3 := by
  have hn0 : n ≠ 0 := by omega
  have ha : adj n ≠ 0 :=
    mul_ne_zero (show n-1 ≠ 0 by omega) (show n+1 ≠ 0 by omega)
  have hnd : ¬3 ∣ n := by
    intro hd
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0 (k := 1)).mp
      (by simpa only [pow_one] using hd)
    omega
  rw [← Nat.prime_three.pow_dvd_iff_le_factorization ha,pow_one]
  rcases (show 3 ∣ n-1 ∨ 3 ∣ n+1 by omega) with h|h
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right h _

private theorem not_simple (m p : ℕ) (hp : p.Prime) (hm : m ≠ 0)
    (h : p ∣ m → p^2 ∣ m) : m.factorization p ≠ 1 := by
  intro he
  have hd : p ∣ m := by
    simpa using (hp.pow_dvd_iff_le_factorization hm).mpr (show 1 ≤ m.factorization p by omega)
  have := (hp.pow_dvd_iff_le_factorization hm).mp (h hd)
  omega

theorem no_simple (a p : ℕ) (ha : 1 ≤ a) (h : Restricted a) (hp : p.Prime) (h5 : 5 ≤ p) :
    (a+1).factorization p ≠ 1 ∧ (adj (a+1)).factorization p ≠ 1 := by
  refine ⟨not_simple _ _ hp (by omega) (h 1 (by decide) p hp h5),?_⟩
  have he : adj (a+1) = a*(a+2) := by simp [adj,Nat.add_assoc]
  rw [he]
  apply not_simple _ _ hp (mul_ne_zero (by omega) (by omega))
  intro hd
  rcases hp.dvd_mul.mp hd with hd|hd
  · exact dvd_mul_of_dvd_left (h 0 (by decide) p hp h5 hd) _
  · exact dvd_mul_of_dvd_right (h 2 (by decide) p hp h5 hd) _

theorem highMass_support (n : ℕ) :
    highMass n = ∑ p ∈ support n,
      (if 5 ≤ p ∧ 3 ≤ n.factorization p then (n.factorization p:ℝ) else 0)*log p := by
  unfold highMass
  rw [sum_filter, ← sum_subset (support_center n)
    (f := fun p => (if 5 ≤ p ∧ 3 ≤ n.factorization p then (n.factorization p:ℝ) else 0)*log p)
    (by
      intro p _ h
      have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp h
      simp [hz])]
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp

theorem sum_cost (n p : ℕ) (hp : p ∈ support n) (f : ℕ → ℝ) :
    (∑ q ∈ support n, (if q = p then f (n.factorization q) else 0) * log q)
      = f (n.factorization p)*log p := by
  rw [sum_eq_single_of_mem p hp,ite_eq_left rfl]
  intro q _ hq
  rw [ite_eq_right hq,zero_mul]

end Erdos137.Mixed
#print axioms Erdos137.Mixed.no_simple
