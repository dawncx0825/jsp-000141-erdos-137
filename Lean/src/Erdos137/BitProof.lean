import Erdos137.BitExtra
import Erdos137.BitMask
import Erdos137.BitResidue

namespace Erdos137

theorem keepBit (a b p d e i k : ℕ) (hi : i < b) (hl : 15 ≤ k) (hu : k ≤ 16)
    (h : ¬ HasSimple (block (a+i+1) k)) : (passBits a b p d e).testBit i = true := by
  unfold passBits
  split
  next ok =>
    obtain ⟨hp,hpr,hd,he⟩ := ok
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
      low_spec a p 15 d i (by omega) (by omega),
      low_spec a (p*p) 16 e i (by positivity) (by omega)]
    by_cases h1 : (a+i)%p < p-15
    · rw [decide_eq_true h1, Bool.true_or]
    by_cases h2 : (a+i)%(p*p) < p*p-16
    · exact (h (hitOfRemainder (a+i) k p (windowPrime_sound hpr)
        (by omega) (by omega) (by omega))).elim
    rw [decide_eq_false h2, decide_eq_false h1]
    rfl
  next => exact (Nat.testBit_two_pow_sub_one b i).trans (decide_eq_true hi)

theorem keepAll (a b i k : ℕ) (ps : List (ℕ × ℕ × ℕ)) (hi : i < b)
    (hl : 15 ≤ k) (hu : k ≤ 16) (h : ¬ HasSimple (block (a+i+1) k)) :
    (residual a b ps).testBit i = true := by
  induction ps with
  | nil => rw [residual, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  | cons entry ps ih =>
    obtain ⟨p,d,e⟩ := entry
    rw [residual, Nat.testBit_and, keepBit a b p d e i k hi hl hu h, ih, Bool.true_and]

theorem bitSegment (a b : ℕ) (ps xs : List (ℕ × ℕ × ℕ))
    (h : residual a b ps = extra a xs) : Rectangle 15 16 (a+1) (a+b) := by
  intro x k hx hx' hl hu
  let i := x-(a+1)
  have he : x = a+i+1 := by unfold i; omega
  rw [he]
  by_contra hn
  have hr := keepAll a b i k ps (by omega) hl hu hn
  rw [h] at hr
  exact hn (extra_hit a i k xs hl hu hr)

end Erdos137
