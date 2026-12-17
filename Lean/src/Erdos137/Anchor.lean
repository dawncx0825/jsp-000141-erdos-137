import Erdos137.WindowCheck
import Erdos137.Pair14

namespace Erdos137

/-- A simple multiple on either side of y, close enough together to cover
every window of length 13 in which y is an interior term. -/
def pairHit (y L R : ℕ) : Bool :=
  let d := y % L
  let e := R - y % R
  windowPrime L && windowPrime R && decide (13 ≤ L ∧ 13 ≤ R) &&
    decide (0 < d ∧ 0 < e) &&
    !((y-d) % (L*L) == 0) && !((y+e) % (R*R) == 0) &&
    decide (d ≤ 1 ∨ e ≤ 1 ∨ d+e ≤ 13)

theorem pairHit_sound (a i L R : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 11)
    (h : pairHit (a+i) L R = true) : HasSimple (block a 13) := by
  simp only [pairHit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨hL,hR⟩,hLl,hRl⟩,hd,he⟩,hLs⟩,hRs⟩,hclose⟩ := h
  by_cases hleft : (a+i)%L ≤ i
  · have hw : a+(i-(a+i)%L) = a+i-(a+i)%L := by omega
    apply simpleAt (i := i-(a+i)%L) (windowPrime_sound hL) (by omega) hLl
    · rw [hw]
      exact ⟨(a+i)/L, by have := Nat.mod_add_div (a+i) L; omega⟩
    · rw [hw, pow_two]
      exact fun hsq => hLs (Nat.mod_eq_zero_of_dvd hsq)
  · have hw : a+(i+(R-(a+i)%R)) = a+i+(R-(a+i)%R) := by omega
    apply simpleAt (i := i+(R-(a+i)%R)) (windowPrime_sound hR) (by omega) hRl
    · rw [hw]
      apply Nat.dvd_of_mod_eq_zero
      have hr := Nat.mod_lt (a+i) (show 0 < R by omega)
      rw [← Nat.mod_add_mod, Nat.add_sub_of_le hr.le, Nat.mod_self]
    · rw [hw,pow_two]
      exact fun hsq => hRs (Nat.mod_eq_zero_of_dvd hsq)

/-- The unique multiple of 13 in the window must be a multiple of 169. -/
theorem anchor13 (a i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 11)
    (h : Powerful (block a 13)) : (a+i)%169 ≤ 11 ∨ 158 ≤ (a+i)%169 := by
  cases a with
  | zero => omega
  | succ n =>
    have he := singletonResidue n 13 13 (by decide) le_rfl (by omega) h
    omega

end Erdos137
