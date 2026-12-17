import Erdos137.Near
import Mathlib.Tactic.IntervalCases

namespace Erdos137

def fresh (y i : ℕ) : Bool :=
  decide (1 ≤ i) && decide (i ≤ 11) && (y.gcd 30 == 1) && (y%7 != 0 || i == 6) && (y%11 != 0 || (decide (2 ≤ i) && decide (i ≤ 10)))

def scan13 (a : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => fresh (a+i) i || scan13 a i

private def sweep13 (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => sweep13 a n && scan13 (a+n) 13

private theorem all13 (a n : ℕ) (hs : sweep13 a n = true) (x : ℕ)
    (hl : a ≤ x) (hu : x < a+n) : scan13 x 13 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sweep13, Bool.and_eq_true] at hs
    by_cases h : x = a+n
    · rw [h]; exact hs.2
    exact ih hs.1 (by omega)

private theorem exists13 (a n : ℕ) (h : scan13 a n = true) :
    ∃ i < n, fresh (a+i) i = true := by
  induction n with
  | zero => simp [scan13] at h
  | succ n ih =>
    rw [scan13, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨n,by omega,h⟩
    obtain ⟨i,hi,ht⟩ := ih h
    exact ⟨i,by omega,ht⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem hasFresh (a : ℕ) : ∃ i < 13, fresh (a+i) i = true := by
  have h : sweep13 0 2310 = true := by decide +kernel
  obtain ⟨i,hi,ht⟩ := exists13 _ _ (all13 _ _ h (a%2310) (by omega) (by omega))
  refine ⟨i,hi,?_⟩
  have hr (p : ℕ) (hp : p ∣ 2310) : (a%2310+i)%p = (a+i)%p := by
    rw [← Nat.mod_add_mod, Nat.mod_mod_of_dvd _ hp, Nat.mod_add_mod]
  have hg : (a%2310+i).gcd 30 = (a+i).gcd 30 := by
    rw [Nat.gcd_comm, Nat.gcd_rec 30, hr 30 (by decide), ← Nat.gcd_rec, Nat.gcd_comm]
  rw [fresh,hg,hr 7 (by decide),hr 11 (by decide)] at ht
  exact ht

theorem cleanPower (a : ℕ) (h : Powerful (block a 13)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 11 ∧ (a+i).Coprime 30 ∧ Powerful (a+i) := by
  obtain ⟨i,hi,hf⟩ := hasFresh a
  simp only [fresh, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨hil,hiu⟩,hg⟩,h7⟩,h11⟩ := hf
  refine ⟨i,hil,hiu,hg,?_⟩
  intro p hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  by_contra hn
  apply (simple_iff _).mp _ h
  refine ⟨p,hpr,simpleOfUnique a 13 i p hpr hi hd hn ?_⟩
  by_cases hm : 13 ≤ p
  · exact uniqueOfLarge a 13 i p hi hm hd
  have he : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
    have hh := hpr.two_le
    interval_cases p <;> revert hpr <;> decide
  have hb : ¬p ∣ 30 := by
    intro d
    have := Nat.dvd_gcd hd d
    rw [hg] at this
    exact hpr.not_dvd_one this
  have hlt : i < p ∧ 12 < i+p := by
    rcases he with rfl|rfl|rfl|rfl|rfl
    · exact (hb (by decide)).elim
    · exact (hb (by decide)).elim
    · exact (hb (by decide)).elim
    · have := h7.resolve_left (not_not.mpr (Nat.mod_eq_zero_of_dvd hd))
      omega
    · have := h11.resolve_left (not_not.mpr (Nat.mod_eq_zero_of_dvd hd))
      omega
  intro l hl hdiv
  have heq := Nat.ModEq.add_left_cancel' a (hdiv.modEq_zero_nat.trans hd.zero_modEq_nat)
  have : l%p = i := Eq.trans heq (Nat.mod_eq_of_lt hlt.1)
  by_cases hlt' : l < p
  · rwa [Nat.mod_eq_of_lt hlt'] at this
  have hm' := Nat.div_add_mod l p
  have hx := Nat.le_mul_of_pos_right p (Nat.div_pos (show p ≤ l by omega) hpr.pos)
  omega

end Erdos137
