import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Factorial.BigOperators

namespace Erdos137.Beal
open Finset

def denTerm (m i : ℕ) : ℕ := 4*(m^2+4*(m-2*i+(2*i-m))^2)

def bulk (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => bulk f n * f n

theorem bulk_eq (f : ℕ → ℕ) (n : ℕ) : bulk f n = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp [bulk]
  | succ n ih => rw [bulk, ih, prod_range_succ]

def factor (i : ℕ) : ℕ :=
  if i < 2 then 1 else
  if i == 2 || i == 3 || i == 5 || i == 7 || i == 11 || i.gcd 39916800 == 1 then i else 1

theorem factor_pos (i : ℕ) : 1 ≤ factor i := by
  unfold factor
  split_ifs <;> omega

theorem factor_prime (p : ℕ) (hp : p.Prime) : factor p = p := by
  have h := hp.two_le
  unfold factor
  rw [ite_eq_right (by omega : ¬ p < 2)]
  apply ite_eq_left
  by_cases h' : p ≤ 11
  · interval_cases p <;> revert hp <;> decide
  · have hd : ¬ p ∣ Nat.factorial 11 := fun d => h' ((hp.dvd_factorial).mp d)
    have he : p.gcd 39916800 = 1 := hp.coprime_iff_not_dvd.mpr hd
    simp [he]

theorem primBound (m : ℕ) : primorial m ≤ bulk factor (m+1) := by
  rw [bulk_eq, primorial]
  refine le_trans ?_ (prod_le_prod_of_subset_of_one_le (filter_subset Nat.Prime (range (m+1)))
    (fun p _ _ => factor_pos p))
  exact le_of_eq (prod_congr rfl fun p hp => (factor_prime p (mem_filter.mp hp).2).symm)

def verified (m d e w : ℕ) : Prop :=
  6 ≤ d ∧ m ≤ d^2 ∧
  2^e * bulk (denTerm m) (m+1) ≤ (9*m*d^2)^(m+1) ∧
  m.factorial * bulk factor (m+1) ≤ 2^w ∧
  2000*(4*d) < 2000*(m+1)+693*e+2000 ∧
  1000+694*w+1000*(4*d)+24940 < (m+1)*12470+1000 ∧
  (182*m+100*d^2)*(1000+694*w)+4*d*1000*(2810*m+100*d^2) <
    (2000*(m+1)+693*e)*1247*m + 4*d*380000*m + 1000*(2810*m+100*d^2)

instance (m d e w : ℕ) : Decidable (verified m d e w) := by
  unfold verified
  infer_instance

end Erdos137.Beal
