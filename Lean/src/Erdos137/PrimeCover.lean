import Erdos137.Certificate

namespace Erdos137

/-- The large-prime witnesses are all less than 513². -/
def largePrime (p : ℕ) : Bool :=
  isPrime p || (decide (2 ≤ p) && decide (p < 513^2) && (p.gcd (Nat.factorial 512) == 1))

theorem largePrime_sound {p : ℕ} (h : largePrime p = true) : p.Prime := by
  simp only [largePrime, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h|⟨⟨hl,hu⟩,hg⟩
  · exact isPrime_sound h
  refine Nat.prime_def_le_sqrt.mpr ⟨hl,?_⟩
  intro m hm hm' hd
  have hs : p.sqrt ≤ 512 := by
    by_contra! hh
    have := Nat.sqrt_le p
    nlinarith
  have hd' := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (hm'.trans hs))
  rw [hg] at hd'
  have := Nat.le_of_dvd (by decide : 0 < 1) hd'
  omega

/-- Prime p covers all starts between the current start and p. -/
def primeCheck (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, a => decide (b < a)
  | n+1, z, a =>
    let p := z % 524288
    decide (a ≤ p) && decide (p < a+128) && largePrime p &&
      primeCheck b n (z/524288) (p+1)

def PrimeCover (a b : ℕ) := ∀ x : ℕ, a ≤ x → x ≤ b →
    ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ p < x + 128

theorem primeCheck_sound {a b n z : ℕ} (h : primeCheck b n z a = true) :
    PrimeCover a b := by
  induction n generalizing a z with
  | zero =>
    simp only [primeCheck, decide_eq_true_eq] at h
    intro x hx hx'
    omega
  | succ n ih =>
    simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨_,hw⟩,hp⟩,hok⟩ := h
    intro x hx hx'
    by_cases h : x ≤ z % 524288
    · exact ⟨_,largePrime_sound hp,h,by omega⟩
    · exact ih hok x (by omega) hx'

theorem joinPrime {a b c : ℕ} (l : PrimeCover a b)
    (r : PrimeCover (b+1) c) : PrimeCover a c := by
  intro x ha hc
  by_cases h : x ≤ b
  · exact l x ha h
  · exact r x (by omega) hc

end Erdos137
