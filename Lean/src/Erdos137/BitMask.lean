import Erdos137.BitTile
import Erdos137.WindowCheck

namespace Erdos137

/-- Bit i says that the remainder of a+i modulo p is below p-k.
The caller ensures the pattern covers the full requested segment. -/
def lowBits (a p k d : ℕ) :=
  tile (2^(p-k)-1) p d >>> (a%p)

theorem low_spec (a p k d i : ℕ) (hp : 0 < p) (hi : i+p ≤ p*2^d) :
    (lowBits a p k d).testBit i = decide ((a+i)%p < p-k) := by
  have hz : 2^(p-k)-1 < 2^p :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have ht := Nat.mod_lt a hp
  rw [lowBits, Nat.testBit_shiftRight, tile_bit _ _ _ _ hp hz (by omega),
    Nat.testBit_two_pow_sub_one, Nat.mod_add_mod]

/-- Conserve a bit if the first fifteen terms miss the prime or
if one of the first sixteen terms may contain its square. -/
def passBits (a b p d e : ℕ) : ℕ :=
  if 17 ≤ p ∧ windowPrime p = true ∧ b+p ≤ p*2^d ∧ b+p*p ≤ p*p*2^e then
    lowBits a p 15 d ||| ((2^b-1) ^^^ lowBits a (p*p) 16 e)
  else 2^b-1

def residual (a b : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 2^b-1
  | (p,d,e)::xs => passBits a b p d e &&& residual a b xs

end Erdos137
