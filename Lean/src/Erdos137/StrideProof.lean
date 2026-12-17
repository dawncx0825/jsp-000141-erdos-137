import Erdos137.StrideMask
import Erdos137.StrideExtra
import Erdos137.Pair14

namespace Erdos137

theorem strideKeep (a p u d v e i : ℕ) (hi : i < 1680265)
    (h : ¬ HasSimple (block (a+20449*i+1) 14)) :
    (stridePass a p u d v e).testBit i = true := by
  unfold stridePass
  split
  next ok =>
    obtain ⟨hp,hpr,hu,hv,hd,he⟩ := ok
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
    by_cases hh : (tile (marks a p u 14) p d).testBit i = true
    · obtain ⟨t,ht,hdiv⟩ := (mark_spec a p u d i (by omega) hu (hi.trans_le hd)).mp hh
      have hs : p^2 ∣ a+20449*i+1+t := by
        by_contra hn
        exact h (simpleAt (windowPrime_sound hpr) ht (by omega) hdiv hn)
      rw [pow_two] at hs
      rw [Bool.or_eq_true]
      exact Or.inr ((mark_spec a (p*p) v e i
        (by nlinarith) hv (hi.trans_le he)).mpr ⟨t,ht,hs⟩)
    · simp [Bool.eq_false_iff.mpr hh]
  next => rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi]

theorem strideKept (a i : ℕ) (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hi : i < 1680265)
    (h : ¬ HasSimple (block (a+20449*i+1) 14)) : (strideRest a ps).testBit i = true := by
  induction ps with
  | nil => rw [strideRest, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  | cons entry ps ih =>
    obtain ⟨p,u,d,v,e⟩ := entry
    rw [strideRest, Nat.testBit_and, strideKeep a p u d v e i hi h, ih, Bool.true_and]

def viable (r : ℕ) : Prop := (r%13 = 12 ∨ r%169 ≥ 155) ∧ (r%11 ≥ 8 ∨ r%121 ≥ 107)

instance (r : ℕ) : Decidable (viable r) := by unfold viable; infer_instance

def skipped (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => skipped a n && decide (¬viable (a+n))

theorem skipped_out (a n : ℕ) (hs : skipped a n = true) (r : ℕ) (hl : a ≤ r) (hr : r < a+n) :
    ¬ viable r := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [skipped, Bool.and_eq_true, decide_eq_true_eq] at hs
    by_cases h : r = a+n
    · rw [h]; exact hs.2
    exact ih hs.1 (by omega)

def StrideRange (lo hi : ℕ) : Prop := ∀ r : ℕ, lo ≤ r → r < hi → viable r →
    ∀ i : ℕ, i < 1680265 → HasSimple (block (r+20449*i+1) 14)

theorem strideRow (lo a : ℕ) (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (xs : List (ℕ × ℕ × ℕ))
    (hs : skipped lo (a-lo) = true) (he : strideRest a ps = strideExtra a xs) :
    StrideRange lo (a+1) := by
  intro r hl hr hv i hi
  have h : r = a := by
    by_contra hn
    exact skipped_out lo (a-lo) hs r hl (by omega) hv
  subst r
  by_contra hn
  have ht := strideKept a i ps hi hn
  rw [he] at ht
  exact hn (strideExtra_hit a i xs ht)

theorem combineStride {a b c : ℕ} (h : StrideRange a b) (h' : StrideRange b c) :
    StrideRange a c := by
  intro r hl hr
  by_cases hm : r < b
  · exact h r hl hm
  · exact h' r (by omega) hr

theorem closeStride (hs : StrideRange 0 20449) (n : ℕ) (hn : n < 2^35) :
    HasSimple (block (n+1) 14) := by
  by_contra h
  have hp := pair14 n (by by_contra hh; exact h ((simple_iff _).mpr hh))
  have hv : viable (n%20449) := by
    unfold viable
    rw [Nat.mod_mod_of_dvd _ (by decide : 13 ∣ 20449),
      Nat.mod_mod_of_dvd _ (by decide : 169 ∣ 20449),
      Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 20449),
      Nat.mod_mod_of_dvd _ (by decide : 121 ∣ 20449)]
    exact hp
  have ht := hs _ (Nat.zero_le _) (Nat.mod_lt _ (by decide)) hv (n/20449) (by omega)
  rw [Nat.mod_add_div] at ht
  exact h ht

end Erdos137
