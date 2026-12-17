import Erdos137.Basic
import Erdos137.Unique

namespace Erdos137

private theorem onePeriod {a p : ℕ} (ha : 0 < a) (hb : a < 2*p) (hd : a % p = 0) :
    a = p := by
  have hle := Nat.le_of_dvd ha (Nat.dvd_of_mod_eq_zero hd)
  rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (show a-p < p by omega)] at hd
  omega

theorem squareOfUnique (a k i p : ℕ) (hp : p.Prime) (hi : i < k)
    (hd : p ∣ a+i) (hu : ∀ l : ℕ, l < k → p ∣ a+l → l = i)
    (h : Powerful (block a k)) : p^2 ∣ a+i := by
  by_contra hs
  exact (simple_iff _).mp ⟨p, hp, simpleOfUnique a k i p hp hi hd hs hu⟩ h

/-- When the first multiple is in the block and the second is outside,
the first must be a multiple of the square. -/
theorem singletonSquare (n k p : ℕ) (hp : p.Prime) (hk : p ≤ k)
    (hs : n%p + k < 2*p) (h : Powerful (block (n+1) k)) :
    p^2 ∣ n+1+(p-1-n%p) := by
  have hr := Nat.mod_lt n hp.pos
  refine squareOfUnique _ _ _ _ hp (by omega) ?_ ?_ h
  · apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_assoc, ← Nat.mod_add_mod, show n%p + (1+(p-1-n%p)) = p by omega,
      Nat.mod_self]
  · intro l hl hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_assoc, ← Nat.mod_add_mod] at hm
    have he := onePeriod (by omega) (by omega) hm
    omega

theorem singletonResidue (n k p : ℕ) (hp : p.Prime) (hk : p ≤ k)
    (hs : n%p + k < 2*p) (h : Powerful (block (n+1) k)) :
    n%(p*p) = p*p - p + n%p := by
  have hd := Nat.mod_eq_zero_of_dvd (singletonSquare n k p hp hk hs h)
  rw [pow_two, Nat.add_assoc, ← Nat.mod_add_mod] at hd
  have hr := Nat.mod_lt n hp.pos
  have ht := Nat.mod_lt n (Nat.mul_pos hp.pos hp.pos)
  have hle := Nat.le_mul_self p
  have he := onePeriod (by omega) (by omega) hd
  omega

/-- The two alternatives for each prime are disjoint. The second gives
exactly twelve further residues modulo 169 and eight modulo 121. -/
theorem pair14Sharp (n : ℕ) (h : Powerful (block (n+1) 14)) :
    (n%13 = 12 ∨ (156 ≤ n%169 ∧ n%169 ≤ 167)) ∧
    (8 ≤ n%11 ∨ (110 ≤ n%121 ∧ n%121 ≤ 117)) := by
  constructor
  · by_cases h₁ : n%13 = 12
    · exact Or.inl h₁
    have he := singletonResidue n 14 13 (by decide) (by decide) (by omega) h
    right
    omega
  · by_cases h₁ : 8 ≤ n%11
    · exact Or.inl h₁
    have he := singletonResidue n 14 11 (by decide) (by decide) (by omega) h
    right
    omega

theorem pair14 (n : ℕ) (h : Powerful (block (n+1) 14)) :
    (n%13 = 12 ∨ n%169 ≥ 155) ∧ (n%11 ≥ 8 ∨ n%121 ≥ 107) := by
  have := pair14Sharp n h
  omega

end Erdos137
