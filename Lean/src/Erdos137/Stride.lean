import Erdos137.BitTile

namespace Erdos137

/-- Offsets along the progression with stride 143² that hit a multiple of p. -/
def marks (a p u : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => marks a p u t ||| (1 <<< ((p - (a+t+1)*u%p)%p))

private theorem marks_lt (a p u k : ℕ) (hp : 0 < p) : marks a p u k < 2^p := by
  induction k with
  | zero => exact Nat.pow_pos (by decide)
  | succ k ih =>
    rw [marks, Nat.one_shiftLeft]
    exact Nat.or_lt_two_pow ih (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hp))

private theorem negMod (z i p : ℕ) (hp : 0 < p) :
    (p - z%p)%p = i%p ↔ (z+i)%p = 0 := by
  have h := Nat.sub_add_cancel (Nat.mod_lt z hp).le
  constructor
  · intro he
    rw [Nat.add_comm, ← Nat.mod_add_mod, ← he, Nat.mod_add_mod, ← Nat.add_mod_mod, h,
      Nat.mod_self]
  · intro he
    calc
      _ = ((p - z%p) + (z+i)%p)%p := by rw [he, Nat.add_zero]
      _ = i%p := by
        rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod, ← Nat.add_mod_mod (p-z%p) z p,
          h, Nat.mod_self, Nat.zero_add]

private theorem stride_mod (b i p u : ℕ) (hp : 0 < p) (hu : (20449*u)%p=1) :
    (p - b*u%p)%p = i%p ↔ p ∣ b + 20449*i := by
  have hi : ((b+20449*i)*u)%p = (b*u+i)%p := by
    rw [Nat.add_mul, Nat.mul_right_comm 20449 i u, ← Nat.add_mod_mod,
      ← Nat.mod_mul_mod, hu, Nat.one_mul, Nat.add_mod_mod]
  rw [negMod _ _ _ hp, ← hi]
  constructor
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    have he := congrArg (fun z : ℕ => (z*20449)%p) h
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm u, ← Nat.mul_mod_mod, hu,
      Nat.mul_one, Nat.zero_mul, Nat.zero_mod] at he
    exact he
  · intro h
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd h u)

private theorem marks_bit (a p u i k : ℕ) (hp : 0 < p) (hu : (20449*u)%p=1) :
    (marks a p u k).testBit (i%p) = true ↔ ∃ t : ℕ, t < k ∧ p ∣ (a + 20449*i + 1 + t) := by
  induction k with
  | zero => simp [marks]
  | succ k ih =>
    rw [marks, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq, stride_mod _ _ _ _ hp hu,
      show a+k+1+20449*i = a+20449*i+1+k by omega]
    constructor
    · rintro (⟨t, ht, hd⟩ | hd)
      · exact ⟨t, by omega, hd⟩
      · exact ⟨k, by omega, hd⟩
    · rintro ⟨t, ht, hd⟩
      by_cases h : t = k
      · subst t; exact .inr hd
      · exact .inl ⟨t, by omega, hd⟩

theorem mark_spec (a p u d i : ℕ) (hp : 1 < p) (hu : (20449*u)%p=1) (hi : i < p*2^d) :
    (tile (marks a p u 14) p d).testBit i = true ↔
      ∃ t : ℕ, t < 14 ∧ p ∣ (a + 20449*i + 1 + t) := by
  have hp' : 0 < p := by omega
  rw [tile_bit _ _ _ _ hp' (marks_lt _ _ _ _ hp') hi]
  exact marks_bit _ _ _ _ _ hp' hu

end Erdos137
