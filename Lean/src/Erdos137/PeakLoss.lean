import Erdos137.Active
import Erdos137.Unique
import Mathlib.Basic.Real.Basic

namespace Erdos137.Beal
open Finset

/-- Charge every omitted exponent to the distance from a chosen peak.
If the peak is simple, charge its entire residue class instead. -/
theorem peakLoss (a m p J : ℕ) (ha : 1 ≤ a) (hp : p.Prime) (hJ : J ≤ m)
    (hmax : ∀ i ≤ m, (a+i).factorization p ≤ (a+J).factorization p)
    (powful : Powerful (block a (m+1))) (g : ℕ → ℝ) (hg : ∀ i ≤ m, 0 ≤ g i)
    (D : ℝ) (hD : 0 ≤ D)
    (hgap : (∑ i ∈ range (m+1), g i * ((gap J i).factorization p : ℝ)) ≤ D)
    (hres : m+1 < p^2 → p ≤ m →
      (∑ i ∈ range (m+1), if i % p = J % p then g i else 0) ≤ D) :
    (∑ i ∈ range (m+1), g i * ((a+i).factorization p : ℝ)) ≤
      g J * (if 2 ≤ (a+J).factorization p then ((a+J).factorization p : ℝ) else 0) + D := by
  by_cases he : 2 ≤ (a+J).factorization p
  · rw [ite_eq_left he]
    refine le_trans ?_ (add_le_add le_rfl hgap)
    have hpeak : g J * ((a+J).factorization p : ℝ) =
        ∑ i ∈ range (m+1), if i = J then g i * ((a+i).factorization p : ℝ) else 0 := by
      rw [sum_ite_eq' _ J, ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hJ))]
    rw [hpeak, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have him := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases h : i = J
    · simp [h, gap]
    rw [ite_eq_right h, zero_add, gap, ite_eq_right h]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (factorization_le_distance a p i J hp h (hmax i him))) (hg i him)
  rw [ite_eq_right he, mul_zero, zero_add]
  by_cases hz : (a+J).factorization p = 0
  · refine le_trans (le_of_eq (sum_eq_zero ?_)) hD
    intro i hi
    have h := (hmax i (Nat.le_of_lt_succ (mem_range.mp hi))).trans_eq hz
    simp [Nat.eq_zero_of_le_zero h]
  have hdiv := Nat.dvd_of_factorization_pos hz
  have hshort : m+1 < p^2 := by
    by_contra! h
    obtain ⟨i, hi, hd⟩ := squareInBlock a p (m+1) hp h
    exact he (((hp.pow_dvd_iff_le_factorization (by omega : a+i ≠ 0)).mp hd).trans
      (hmax i (Nat.le_of_lt_succ hi)))
  have hsmall : p ≤ m := by
    by_contra! h
    have hu := uniqueOfLarge a (m+1) J p (by omega) (by omega) hdiv
    have hs : ¬ p^2 ∣ a+J := fun hd =>
      he ((hp.pow_dvd_iff_le_factorization (by omega : a+J ≠ 0)).mp hd)
    have hsimp := simpleOfUnique a (m+1) J p hp (by omega) hdiv hs hu
    exact (simple_iff _).mp ⟨p, hp, hsimp⟩ powful
  refine le_trans (sum_le_sum ?_) (hres hshort hsmall)
  intro i hi
  have him := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases hz' : (a+i).factorization p = 0
  · rw [hz', Nat.cast_zero, mul_zero]
    split
    · exact hg i him
    · exact le_rfl
  have hu := Nat.dvd_of_factorization_pos hz'
  have hmod : i % p = J % p :=
    Nat.ModEq.add_left_cancel' a (hu.modEq_zero_nat.trans hdiv.zero_modEq_nat)
  have h1 : (a+i).factorization p = 1 := by
    have := hmax i him
    omega
  simp [hmod, h1]

end Erdos137.Beal
