import Erdos137.Near
import Mathlib.Data.Nat.Factorial.BigOperators

namespace Erdos137
open Nat Finset

/-- If the binomial coefficient has only small prime divisors,
the ones above X/3 also disappear by the carry criterion. -/
theorem chooseUpper (X k t d : ℕ) (hx : 6 ≤ X) (hk : 2*k ≤ X)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ X.choose k → p ≤ k)
    (cut : ∀ p : ℕ, t < p → X < p^(d+1)) :
    X.choose k ≤ X^t * 4^(min k (X/3)*d) := by
  let m := min k (X/3)
  let S := (range (m+1)).filter Nat.Prime
  let f := fun p => p ^ (X.choose k).factorization p
  have eq : (∏ p ∈ S, f p) = X.choose k := by
    refine Eq.trans ?_ (prod_pow_factorization_choose X k (by omega))
    apply prod_subset
    · intro p hp
      simp only [S, m, mem_filter, mem_range] at hp
      rw [mem_range]
      omega
    intro p _ h
    dsimp only [f]
    suffices (X.choose k).factorization p = 0 by rw [this, pow_zero]
    by_cases hp : p.Prime
    · by_contra hn
      have hpk := smooth p hp (dvd_of_factorization_pos hn)
      simp only [S, m, mem_filter, mem_range, hp, and_true] at h
      exact hn (factorization_choose_of_lt_three_mul (by omega) hpk (by omega) (by omega))
    · exact factorization_eq_zero_of_not_prime _ hp
  rw [← eq, ← prod_filter_mul_prod_filter_not S (· ≤ t), pow_mul]
  apply Nat.mul_le_mul
  · refine (Finset.prod_le_prod fun p _ => (show f p ≤ X from
      pow_factorization_choose_le (by omega))).trans ?_
    rw [prod_const]
    apply pow_right_mono₀ (by omega : 1 ≤ X)
    have he : (Icc 1 t).card = t := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    refine (card_le_card ?_).trans he.le
    intro p hp
    obtain ⟨hm,ht⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hm).2.one_lt.le, ht⟩
  · refine le_trans ?_ (Nat.pow_le_pow_left (primorial_le_four_pow m) d)
    change _ ≤ (∏ p ∈ S, p)^d
    rw [← prod_pow]
    refine (Finset.prod_le_prod fun p hp => (show f p ≤ p^d from ?_)).trans ?_
    · obtain ⟨hm,ht⟩ := mem_filter.mp hp
      apply pow_right_mono₀ (mem_filter.mp hm).2.one_lt.le
      exact factorization_choose_le_log.trans (Nat.lt_succ_iff.mp
        (Nat.log_lt_of_lt_pow (by omega : X ≠ 0) (cut p (by omega))))
    · exact prod_le_prod_of_subset_of_one_le (filter_subset _ _) fun p hp _ =>
        one_le_pow₀ (mem_filter.mp hp).2.one_lt.le

theorem chooseScale (X k : ℕ) (hk : 2*k ≤ X) :
    X^k * centralBinom k ≤ (2*k)^k * X.choose k := by
  have h : X^k * (2*k).descFactorial k ≤ (2*k)^k * X.descFactorial k := by
    rw [descFactorial_eq_prod_range, descFactorial_eq_prod_range]
    have e : ∀ v : ℕ, v^k = ∏ _i ∈ range k, v := by simp
    rw [e X, e (2*k), ← prod_mul_distrib, ← prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i hi
    rw [mem_range] at hi
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm X (2*k)]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right i hk) _
  rw [descFactorial_eq_factorial_mul_choose, descFactorial_eq_factorial_mul_choose,
    mul_left_comm, mul_left_comm ((2*k)^k)] at h
  exact le_of_mul_le_mul_left h (factorial_pos _)

theorem block_choose (a k X : ℕ) (ha : 1 ≤ a) (hx : X = a+k-1) :
    X.choose k ∣ block a k := by
  have e : block a k = X.descFactorial k := by
    rw [block, descFactorial_eq_prod_range, ← prod_range_reflect (fun i => X-i) k]
    apply prod_congr rfl
    intro i hi
    rw [mem_range] at hi
    omega
  rw [e, descFactorial_eq_factorial_mul_choose]
  exact dvd_mul_left _ _

end Erdos137
