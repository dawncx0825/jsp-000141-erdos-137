import Erdos137.Short
import Erdos137.LogPrimes

open Real
namespace Erdos137

/-- Height budget in tenths of a bit. Rows index the valuation at 2,
columns the valuation at 3, with the final row and column saturated. -/
def cap (i j : ℕ) : ℕ :=
  if i = 0 then (if j = 0 then 671 else if j = 1 then 585 else 421)
  else if i = 1 then (if j = 0 then 617 else if j = 1 then 530 else 367)
  else (if j = 0 then 513 else if j = 1 then 427 else 264)

theorem cap_le (i j : ℕ) : cap i j ≤ 671 := by
  unfold cap
  split_ifs <;> decide

/-- Conditional analytic input used only for centres at least 2^44. -/
def HeightInput : Prop :=
  ∀ a : ℕ, 1 ≤ a → Restricted a → 2^44 ≤ a+1 →
    10 * log ((a+1 : ℕ) : ℝ) +
      5 * (∑ p ∈ (a+1).primeFactors.filter
        (fun p => 5 ≤ p ∧ 3 ≤ (a+1).factorization p),
          ((a+1).factorization p : ℝ) * log (p : ℝ)) ≤
    (cap ((a+1).factorization 2) ((a+1).factorization 3) : ℝ) * log 2

/-- The entire logarithm of a cube coprime to 6 is charged to the
high-exponent terms, even if the cube base is not squarefree. -/
private theorem cubeMass (n t : ℕ) (hn : n ≠ 0) (ht1 : t ≠ 0) (ht2 : t.Coprime 6)
    (ht3 : t^3 ∣ n) :
    log ((t^3 : ℕ) : ℝ) ≤
      ∑ p ∈ n.primeFactors.filter (fun p => 5 ≤ p ∧ 3 ≤ n.factorization p),
        (n.factorization p : ℝ) * log (p : ℝ) := by
  let P := n.primeFactors.filter (fun p => 5 ≤ p ∧ 3 ≤ n.factorization p)
  have hp : (t^3).primeFactors ⊆ P := by
    intro p hm
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have hdt := hpr.dvd_of_dvd_pow hd
    have h5 : 5 ≤ p := by
      have h6 : ¬p ∣ 6 := by
        intro h6
        have hg := Nat.dvd_gcd hdt h6
        rw [ht2.gcd_eq_one] at hg
        exact hpr.not_dvd_one hg
      have hl := hpr.two_le
      by_contra! hu
      interval_cases p
      · exact h6 (by decide)
      · exact h6 (by decide)
      · exact (show ¬ Nat.Prime 4 by decide) hpr
    exact Finset.mem_filter.mpr ⟨hpr.mem_primeFactors (hd.trans ht3) hn, h5,
      (hpr.pow_dvd_iff_le_factorization hn).mp ((pow_dvd_pow_of_dvd hdt 3).trans ht3)⟩
  have ht0 := pow_ne_zero 3 ht1
  rw [Beal.log_primes (t^3) ht0 P hp]
  apply Finset.sum_le_sum
  intro p hm
  have hpr := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hm).1).1
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Nat.factorization_le_iff_dvd ht0 hn).mpr ht3 p))
    (log_nonneg (by exact_mod_cast hpr.one_lt.le))

theorem weightedCenter (ht : HeightInput) (a : ℕ) (ha : 1 ≤ a) (h : Restricted a)
    (t : ℕ) (ht1 : t ≠ 0) (ht2 : t.Coprime 6) (ht3 : t^3 ∣ a+1)
    (hbig : 2^44 ≤ a+1) :
    ((a+1)^2*t^3)^5 ≤ 2^(cap ((a+1).factorization 2) ((a+1).factorization 3)) := by
  have hm := cubeMass (a+1) t (by omega) ht1 ht2 ht3
  have hi := ht a ha h hbig
  have ht0 : 0 < ((t^3 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero 3 ht1)
  have hn0 : 0 < ((a+1 : ℕ) : ℝ) := by positivity
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
  conv_rhs => rw [Nat.cast_pow, Nat.cast_ofNat]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_mul (by positivity) ht0.ne', log_pow, log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hm, hi]

set_option exponentiation.threshold 700 in
theorem boundedCenter (ht : HeightInput) (a : ℕ) (ha : 1 ≤ a) (h : Restricted a) :
    a+1 ≤ 2^68 := by
  by_cases hbig : 2^44 ≤ a+1
  · have hw := weightedCenter ht a ha h 1 (by decide) (by decide) (by simp) hbig
    rw [one_pow, mul_one, ← pow_mul] at hw
    apply (Nat.pow_le_pow_iff_left (by decide : 2*5 ≠ 0)).mp
    rw [← pow_mul]
    exact hw.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      ((cap_le _ _).trans (by decide : 671 ≤ 68*(2*5))))
  · exact (le_of_not_ge hbig).trans (by decide)

end Erdos137

#print axioms Erdos137.weightedCenter
#print axioms Erdos137.boundedCenter
