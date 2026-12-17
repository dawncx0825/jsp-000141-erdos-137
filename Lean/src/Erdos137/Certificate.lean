import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Erdos137.Near

namespace Erdos137

/-- All starting points from a through b, with both length endpoints included. -/
def Rectangle (lo hi a b : ℕ) : Prop :=
  ∀ x k : ℕ, a ≤ x → x ≤ b → lo ≤ k → k ≤ hi → HasSimple (block x k)



def isPrime (p : ℕ) : Bool :=
  (p == 23 || p == 37 || p == 41 || p == 43) ||
  (decide (2 ≤ p) && decide (p ≤ 2000) && (p.gcd 2658271574788448768043625811014615890319638528000000000 == 1))

theorem isPrime_sound {p : ℕ} (h : isPrime p = true) : p.Prime := by
  simp only [isPrime, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (((rfl|rfl)|rfl)|rfl)|⟨⟨hl,hu⟩,hg⟩
  · decide
  · decide
  · decide
  · decide
  rw [show 2658271574788448768043625811014615890319638528000000000 = Nat.factorial 44 by decide] at hg
  refine Nat.prime_def_le_sqrt.mpr ⟨hl,?_⟩
  intro m hm hm' hd
  have hs : p.sqrt ≤ 44 := by
    by_contra! hh
    have := Nat.sqrt_le p
    nlinarith
  have hd' := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (hm'.trans hs))
  rw [hg] at hd'
  have := Nat.le_of_dvd (by decide : 0 < 1) hd'
  omega

def ok (lo hi b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, a => decide (b < a)
  | n+1, z, a =>
    let w := z / 2048 % 524288
    let p := z % 2048
    decide (a ≤ w) && decide (w < a+lo) && decide (hi ≤ p) &&
      isPrime p && (w % p == 0) && !(w % (p*p) == 0) &&
      ok lo hi b n (z/1073741824) (w+1)
theorem ok_sound {lo hi a b n z : ℕ} (h : ok lo hi b n z a = true) :
    Rectangle lo hi a b := by
  induction n generalizing a z with
  | zero =>
    simp only [ok, decide_eq_true_eq] at h
    intro x k hx hx' _ _
    omega
  | succ n ih =>
    simp only [ok, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq, beq_eq_false_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨_,hw⟩,hph⟩,hp⟩,hd⟩,hs⟩,hok⟩ := h
    let w := z / 2048 % 524288
    let p := z % 2048
    intro x k hx hx' hk hk'
    by_cases h : x ≤ w
    · have he : x + (w-x) = w := Nat.add_sub_of_le h
      apply simpleAt (i := w-x) (isPrime_sound hp) (by omega) (hk'.trans hph)
      · rw [he]
        exact Nat.dvd_of_mod_eq_zero hd
      · rw [he, pow_two]
        exact fun ht => hs (Nat.mod_eq_zero_of_dvd ht)
    · exact ih hok x k (by omega) hx' hk hk'

theorem join {lo hi a b c : ℕ} (l : Rectangle lo hi a b)
    (r : Rectangle lo hi (b+1) c) : Rectangle lo hi a c := by
  intro x k ha hc hlo hhi
  by_cases h : x ≤ b
  · exact l x k ha h hlo hhi
  · exact r x k (by omega) hc hlo hhi

end Erdos137
