import Erdos137.Weak

namespace Erdos137

/-- A factor coprime to its cofactor inherits the square divisibility.
All its nontrivial divisors exceed B, so two nontrivial bases in the
square times cube parametrization would already contribute B^5. -/
theorem roughPower (z u B : ℕ) (h : Weak z) (hu : u ∣ z) (hco : u.Coprime (z/u))
    (hb : 4 ≤ B) (hg : u.Coprime (Nat.factorial B)) (hs : u < B^5) :
    (∃ b : ℕ, u=b^2) ∨ (∃ c : ℕ, u=c^3) := by
  by_cases hz : u = 0
  · exact Or.inl ⟨0, by simp [hz]⟩
  have large (d : ℕ) (hd : d ∣ u) (hd' : 1 < d) : B < d := by
    by_contra! hle
    have hdg := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hle)
    rw [hg.gcd_eq_one] at hdg
    exact (not_le_of_gt hd') (Nat.le_of_dvd (by decide : 0 < 1) hdg)
  have hp : Powerful u := by
    intro p hm
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have hbp := large p hd hpr.one_lt
    have hpz := h p hpr (by omega) (hd.trans hu)
    have hcp := Nat.Coprime.of_dvd_left hd hco
    apply (hcp.pow_left 2).dvd_of_dvd_mul_right
    rw [Nat.mul_div_cancel' hu]
    exact hpz
  obtain ⟨b,c,hl,hr,he⟩ := powerParam u (by omega) hp
  by_cases hb1 : b = 1
  · exact Or.inr ⟨c, by simpa [hb1] using he⟩
  by_cases hc1 : c = 1
  · exact Or.inl ⟨b, by simpa [hc1] using he⟩
  have hbl := large b (by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_pow_self b (by decide)) _) (by omega)
  have hcl := large c (by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow_self c (by decide)) _) (by omega)
  have hle : B^5 ≤ u := by
    rw [he, show 5 = 2+3 by decide, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hbl.le 2) (Nat.pow_le_pow_left hcl.le 3)
  exact (not_le_of_gt hs hle).elim

theorem roughReject (z u B r s : ℕ) (h : Weak z) (hu : u ∣ z) (hco : u.Coprime (z/u))
    (hb : 4 ≤ B) (hg : u.Coprime (Nat.factorial B)) (hs : u < B^5)
    (hr : r^2 < u ∧ u < (r+1)^2) (ht : s^3 < u ∧ u < (s+1)^3) : False := by
  rcases roughPower z u B h hu hco hb hg hs with ⟨b,hb⟩ | ⟨c,hc⟩
  · rw [hb] at hr
    rcases Nat.lt_or_ge r b with hlt | hge
    · exact not_le_of_gt hr.2 (Nat.pow_le_pow_left hlt 2)
    · exact not_le_of_gt hr.1 (Nat.pow_le_pow_left hge 2)
  · rw [hc] at ht
    rcases Nat.lt_or_ge s c with hlt | hge
    · exact not_le_of_gt ht.2 (Nat.pow_le_pow_left hlt 3)
    · exact not_le_of_gt ht.1 (Nat.pow_le_pow_left hge 3)

end Erdos137
