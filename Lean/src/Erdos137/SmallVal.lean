import Erdos137.PeakLoss
import Erdos137.SmallNat

namespace Erdos137.Beal
open Finset

/-- Read at most the specified number of factors of p. -/
def smallVal (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, n => if n % p = 0 then smallVal p d (n / p) + 1 else 0

def activeCost (m p J : ℕ) (v : ℕ → ℕ) : ℕ :=
  tally (fun i => v i * smallVal p 5 (gap J i)) (m+1)

theorem smallVal_bound (p d n : ℕ) (hp : p.Prime) (hd : n.factorization p ≤ d) :
    n.factorization p ≤ smallVal p d n := by
  induction d generalizing n with
  | zero => exact hd
  | succ d ih =>
    rw [smallVal]
    split
    next he =>
      have h : (n / p).factorization p = n.factorization p - 1 := by
        rw [Nat.factorization_div (Nat.dvd_of_mod_eq_zero he), Finsupp.tsub_apply,
          hp.factorization_self]
      have := ih (n / p) (by omega)
      omega
    next he =>
      exact (Nat.factorization_eq_zero_of_not_dvd
        (fun h => he (Nat.mod_eq_zero_of_dvd h))).le

theorem activeBound (m p J : ℕ) (v : ℕ → ℕ) (hm : m ≤ 33) (hp : p.Prime)
    (hJ : J ≤ m) :
    (∑ i ∈ range (m+1), v i * (gap J i).factorization p) ≤ activeCost m p J v := by
  rw [activeCost, tally_eq]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  apply Nat.mul_le_mul_left
  apply smallVal_bound p 5 _ hp
  have hg : 0 < gap J i ∧ gap J i ≤ 33 := by
    unfold gap
    split <;> omega
  by_contra! h
  have h6 : p^6 ∣ gap J i := (hp.pow_dvd_iff_le_factorization hg.1.ne').mpr h
  have hl := (Nat.pow_le_pow_left hp.two_le 6).trans (Nat.le_of_dvd hg.1 h6)
  omega

end Erdos137.Beal
