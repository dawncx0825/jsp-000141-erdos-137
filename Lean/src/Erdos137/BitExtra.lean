import Erdos137.WindowCheck

namespace Erdos137

/-- Each valid triple certifies the bit of its start using one common
position for both block lengths 15 and 16. -/
def extra (a : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (i,t,p) :: xs =>
    let w := a+i+1+t
    if decide (17 ≤ p) && windowPrime p && decide (t < 15) &&
        (w % p == 0) && !(w % (p*p) == 0) then
      (1 <<< i) ||| extra a xs
    else extra a xs

theorem extra_hit (a i k : ℕ) (xs : List (ℕ × ℕ × ℕ)) (hl : 15 ≤ k) (hu : k ≤ 16)
    (h : (extra a xs).testBit i = true) : HasSimple (block (a+i+1) k) := by
  induction xs with
  | nil => simp [extra] at h
  | cons entry xs ih =>
    obtain ⟨j,t,p⟩ := entry
    simp only [extra] at h
    split at h
    next ok =>
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_true_eq] at h
      rcases h with rfl | h
      · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
          decide_eq_true_eq, beq_eq_false_iff_ne] at ok
        obtain ⟨⟨⟨⟨hp,hpr⟩,ht⟩,hd⟩,hs⟩ := ok
        apply simpleAt (windowPrime_sound hpr) (ht.trans_le hl) (by omega)
        · exact Nat.dvd_of_mod_eq_zero hd
        · rw [pow_two]
          exact fun hh => hs (Nat.mod_eq_zero_of_dvd hh)
      · exact ih h
    next => exact ih h

end Erdos137
