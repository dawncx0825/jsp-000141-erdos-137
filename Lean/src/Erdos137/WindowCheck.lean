import Erdos137.PrimeCover

namespace Erdos137

def windowPrime (p : ℕ) : Bool :=
  (p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 || p == 29 || p == 31) ||
  largePrime p

theorem windowPrime_sound {p : ℕ} (h : windowPrime p = true) : p.Prime := by
  unfold windowPrime at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl <;> decide
  · exact largePrime_sound h

/-- There is a term in the window of width u divisible exactly once by
some prime at least v. This does not assert uniqueness across a longer block. -/
def Window (u v a b : ℕ) := ∀ x : ℕ, a ≤ x → x ≤ b →
  ∃ t p : ℕ, t < u ∧ p.Prime ∧ v ≤ p ∧ p ∣ x+t ∧ ¬ p^2 ∣ x+t

def windowCheck (u v b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, a => decide (b < a)
  | n+1, z, a =>
    let w := z / 524288 % 524288
    let p := z % 524288
    decide (a ≤ w) && decide (w < a+u) && decide (v ≤ p) && windowPrime p &&
      (w % p == 0) && !(w % (p*p) == 0) &&
      windowCheck u v b n (z/274877906944) (w+1)

theorem windowCheck_sound {u v a b n z : ℕ} (h : windowCheck u v b n z a = true) :
    Window u v a b := by
  induction n generalizing a z with
  | zero =>
    simp only [windowCheck, decide_eq_true_eq] at h
    intro x hx hx'
    omega
  | succ n ih =>
    simp only [windowCheck, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq, beq_eq_false_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨_,hw⟩,hph⟩,hp⟩,hd⟩,hs⟩,hok⟩ := h
    let w := z / 524288 % 524288
    intro x hx hx'
    by_cases h : x ≤ w
    · have he : x + (w-x) = w := Nat.add_sub_of_le h
      refine ⟨w-x,_, by omega,windowPrime_sound hp,hph,?_,?_⟩
      · rw [he]
        exact Nat.dvd_of_mod_eq_zero hd
      · rw [he, pow_two]
        exact fun ht => hs (Nat.mod_eq_zero_of_dvd ht)
    · exact ih hok x (by omega) hx'

theorem joinWindow {u v a b c : ℕ} (l : Window u v a b) (r : Window u v (b+1) c) :
    Window u v a c := by
  intro x ha hc
  by_cases h : x ≤ b
  · exact l x ha h
  · exact r x (by omega) hc

end Erdos137
