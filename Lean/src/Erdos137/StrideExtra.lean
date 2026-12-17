import Erdos137.WindowCheck

namespace Erdos137

set_option maxRecDepth 5000 in
/-- The additional witness for the block beginning at 14586306845. -/
theorem prime1009433 : Nat.Prime 1009433 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hm' hd
  have he : Nat.gcd 1009433 (Nat.factorial 1004) = 1 := by decide +kernel
  have hm₀ : m ≤ 1004 := hm'.trans (by decide +kernel)
  have hg := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hm₀)
  rw [he] at hg
  have := Nat.le_of_dvd (show 0 < 1 by decide) hg
  omega

private theorem stridePrime_sound {p : ℕ} (h : (windowPrime p || (p == 1009433)) = true) :
    p.Prime := by
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | rfl
  · exact windowPrime_sound h
  · exact prime1009433

/-- Mark certified indices on the progression with stride 13² × 11². -/
def strideExtra (a : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (i,t,p) :: xs =>
    let w := a+20449*i+1+t
    if decide (17 ≤ p) && (windowPrime p || (p == 1009433)) && decide (t < 14) &&
        (w % p == 0) && !(w % (p*p) == 0) then
      (1 <<< i) ||| strideExtra a xs
    else strideExtra a xs

theorem strideExtra_hit (a i : ℕ) (xs : List (ℕ × ℕ × ℕ))
    (h : (strideExtra a xs).testBit i = true) : HasSimple (block (a+20449*i+1) 14) := by
  induction xs with
  | nil => simp [strideExtra] at h
  | cons entry xs ih =>
    obtain ⟨j,t,p⟩ := entry
    simp only [strideExtra] at h
    split at h
    next ok =>
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_true_eq] at h
      rcases h with rfl | h
      · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
          decide_eq_true_eq, beq_eq_false_iff_ne] at ok
        obtain ⟨⟨⟨⟨hp,hpr⟩,ht⟩,hd⟩,hs⟩ := ok
        apply simpleAt (stridePrime_sound hpr) ht (by omega)
        · exact Nat.dvd_of_mod_eq_zero hd
        · rw [pow_two]
          exact fun hh => hs (Nat.mod_eq_zero_of_dvd hh)
      · exact ih h
    next => exact ih h

end Erdos137
