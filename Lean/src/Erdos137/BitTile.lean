import Mathlib.Data.Nat.Bitwise

namespace Erdos137

/-- Repeat the low p bits of the input in 2^d consecutive copies. -/
def tile (z p : ℕ) : ℕ → ℕ
  | 0 => z
  | d+1 =>
    let y := tile z p d
    y ||| (y <<< (p*2^d))

theorem tile_lt (z p d : ℕ) (hz : z < 2^p) : tile z p d < 2^(p*2^d) := by
  induction d with
  | zero => simpa [tile] using hz
  | succ d ih =>
    rw [tile, Nat.pow_succ 2 d, ← Nat.mul_assoc, Nat.mul_two]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    · rw [Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.pow_pos (by decide))

theorem tile_bit (z p d i : ℕ) (hp : 0 < p) (hz : z < 2^p) (hi : i < p*2^d) :
    (tile z p d).testBit i = z.testBit (i%p) := by
  induction d generalizing i with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at hi
    rw [tile, (Nat.mod_eq_iff_lt hp.ne').mpr hi]
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two] at hi
    simp only [tile, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : p*2^d ≤ i
    · have ht : tile z p d < 2^i :=
        Nat.lt_of_lt_of_le (tile_lt z p d hz) (Nat.pow_le_pow_right (by decide) h)
      have hi' : i - p*2^d < p*2^d := by omega
      rw [Nat.testBit_lt_two_pow ht, decide_eq_true h, Bool.true_and, Bool.false_or,
        ih _ hi', Nat.sub_mul_mod h]
    · rw [decide_eq_false h, Bool.false_and, Bool.or_false, ih _ (Nat.lt_of_not_ge h)]

end Erdos137
