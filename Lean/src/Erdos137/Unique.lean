import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs

namespace Erdos137

/-- A simple prime factor of one term remains simple if it divides no other term. -/
theorem simpleOfUnique (a k i p : ℕ) (hp : p.Prime) (hi : i < k) (hd : p ∣ a + i)
    (hs : ¬ p ^ 2 ∣ a + i) (hu : ∀ l : ℕ, l < k → p ∣ a + l → l = i) :
    p ∣ (∏ l ∈ Finset.range k, (a + l)) ∧ ¬ p ^ 2 ∣ (∏ l ∈ Finset.range k, (a + l)) := by
  have hrest : p.Coprime (∏ l ∈ (Finset.range k).erase i, (a + l)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro l hl
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hl
    exact hp.coprime_iff_not_dvd.mpr fun hdiv => hne (hu l (Finset.mem_range.mp hmem) hdiv)
  rw [← Finset.mul_prod_erase (Finset.range k) (fun l => a + l) (Finset.mem_range.mpr hi)]
  refine ⟨dvd_mul_of_dvd_left hd _, ?_⟩
  intro hsq
  exact hs ((hrest.pow_left 2).dvd_of_dvd_mul_right hsq)

/-- A block of length at most the modulus has at most one multiple of it. -/
theorem uniqueOfLarge (a k i p : ℕ) (hi : i < k) (hk : k ≤ p) (hd : p ∣ a + i) :
    ∀ l : ℕ, l < k → p ∣ a + l → l = i := by
  intro l hl hdiv
  have h := Nat.ModEq.add_left_cancel' a (hdiv.modEq_zero_nat.trans hd.zero_modEq_nat)
  exact h.eq_of_lt_of_lt (hl.trans_le hk) (hi.trans_le hk)

end Erdos137
