import Erdos137.Mass
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

namespace Erdos137
open Finset

/-- The distance product skips the distinguished position. -/
def gap (j i : ℕ) := if i = j then 1 else i-j+(j-i)

theorem gap_product (m j : ℕ) (hj : j ≤ m) :
    (∏ i ∈ range (m+1), gap j i) = j.factorial * (m-j).factorial := by
  rw [show m+1 = j+(m-j+1) by omega, prod_range_add, prod_range_succ']
  have h : gap j (j + 0) = 1 := by simp [gap]
  rw [h, mul_one, Nat.factorial_eq_prod_range_add_one, Nat.factorial_eq_prod_range_add_one]
  congr 1
  · rw [← prod_range_reflect (gap j) j]
    apply prod_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold gap
    split <;> omega
  · apply prod_congr rfl
    intro i _
    unfold gap
    split <;> omega

theorem omitted_mass (a p m j : ℕ) (hp : p.Prime) (hj : j ≤ m)
    (hmax : ∀ i ≤ m, (a+i).factorization p ≤ (a+j).factorization p) :
    (∑ i ∈ range (m+1), if i = j then 0 else (a+i).factorization p)
      ≤ m.factorial.factorization p := by
  have hn : ∀ i ∈ range (m+1), gap j i ≠ 0 := by
    intro i _
    unfold gap
    split <;> omega
  have hd : (∏ i ∈ range (m+1), gap j i) ∣ m.factorial := by
    rw [gap_product m j hj]
    exact Nat.factorial_mul_factorial_dvd_factorial hj
  have h := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hn)
    (Nat.factorial_ne_zero m)).mpr hd p
  rw [Nat.factorization_prod_apply hn] at h
  refine le_trans (sum_le_sum ?_) h
  intro i hi
  rw [mem_range] at hi
  by_cases he : i = j
  · simp [he]
  rw [ite_eq_right he, gap, ite_eq_right he]
  exact factorization_le_distance a p i j hp he (hmax i (by omega))

end Erdos137
