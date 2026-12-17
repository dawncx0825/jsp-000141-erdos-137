import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max

namespace Erdos137

/-- If a position maximizes the exponent of p, all other contributions are
controlled by the distance to that position. -/
theorem factorization_le_distance (a p i j : ℕ) (hp : p.Prime)
    (hne : i ≠ j)
    (hmax : (a+i).factorization p ≤ (a+j).factorization p) :
    (a+i).factorization p ≤ (i-j+(j-i)).factorization p := by
  by_cases ha : a+i = 0
  · simp [ha]
  by_cases hj : a+j = 0
  · rw [hj] at hmax
    exact hmax.trans (show (0 : ℕ).factorization p ≤ (i-j+(j-i)).factorization p by simp)
  let e := (a+i).factorization p
  have h1 : p^e ∣ a+i := (hp.pow_dvd_iff_le_factorization ha).mpr le_rfl
  have h2 : p^e ∣ a+j := (hp.pow_dvd_iff_le_factorization hj).mpr hmax
  apply (hp.pow_dvd_iff_le_factorization (by omega : i-j+(j-i) ≠ 0)).mp
  rcases lt_or_gt_of_ne hne with h | h
  · rw [show i-j+(j-i) = (a+j)-(a+i) by omega]
    exact Nat.dvd_sub h2 h1
  · rw [show i-j+(j-i) = (a+i)-(a+j) by omega]
    exact Nat.dvd_sub h1 h2

/-- The maximum exponent cannot be one if p² fits into the length. -/
theorem squareInBlock (a p k : ℕ) (hp : p.Prime) (hk : p^2 ≤ k) :
    ∃ i : ℕ, i < k ∧ p^2 ∣ a+i := by
  have hpos := pow_pos hp.pos 2
  by_cases h : a % p^2 = 0
  · exact ⟨0, by omega, by simpa using Nat.dvd_of_mod_eq_zero h⟩
  refine ⟨p^2 - a % p^2, lt_of_lt_of_le (Nat.sub_lt hpos (Nat.pos_of_ne_zero h)) hk, ?_⟩
  have hm := Nat.mod_lt a hpos
  rw [show a + (p^2 - a % p^2) = (a - a % p^2) + p^2 by
        have := Nat.mod_le a (p^2)
        omega]
  apply dvd_add _ (dvd_refl _)
  have := Nat.mod_add_div a (p^2)
  exact ⟨a / p^2, by omega⟩

end Erdos137
