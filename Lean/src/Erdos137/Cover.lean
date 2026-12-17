import Mathlib.Data.Nat.Prime.Basic

/-! A block of length 3 through 12 has three consecutive positions at which
no prime at least five is shared with another term of the block. -/

namespace Erdos137

private theorem positionGap {a p i l : ℕ} (hi : p ∣ a + i) (hl : p ∣ a + l) :
    l = i ∨ i + p ≤ l ∨ l + p ≤ i := by
  rcases lt_trichotomy i l with h | h | h
  · have := Nat.le_of_dvd (by omega : 0 < a + l - (a + i)) (Nat.dvd_sub hl hi)
    omega
  · exact Or.inl h.symm
  · have := Nat.le_of_dvd (by omega : 0 < a + i - (a + l)) (Nat.dvd_sub hi hl)
    omega

/-- In six consecutive positions, start just after a multiple of five in
the first three, or use those first three if there is no such multiple. -/
private theorem avoidFive (a s : ℕ) :
    ∃ j : ℕ, s ≤ j ∧ j + 2 ≤ s + 5 ∧
      ∀ i : ℕ, j ≤ i → i ≤ j + 2 → ¬ 5 ∣ a + i := by
  by_cases h : ∃ u : ℕ, s ≤ u ∧ u ≤ s + 2 ∧ 5 ∣ a + u
  · obtain ⟨u, hu, hu', hd⟩ := h
    refine ⟨u + 1, by omega, by omega, ?_⟩
    intro i hi hi' hdiv
    have := positionGap hd hdiv
    omega
  · exact ⟨s, le_rfl, by omega, fun i hi hi' hd ↦ h ⟨i, hi, hi', hd⟩⟩

/-- Choose six positions between successive multiples of seven when
such a pair occurs. For lengths at least eight keep both endpoints out. -/
private theorem sixPositions (a k : ℕ) (hk : 6 ≤ k) :
    ∃ s : ℕ, s + 5 < k ∧ (8 ≤ k → 1 ≤ s ∧ s + 6 < k) ∧
      ∀ i : ℕ, s ≤ i → i ≤ s + 5 → 7 ∣ a + i →
        ∀ l : ℕ, l < k → 7 ∣ a + l → l = i := by
  by_cases h : ∃ u : ℕ, u + 7 < k ∧ 7 ∣ a + u
  · obtain ⟨u, hu, hd⟩ := h
    refine ⟨u + 1, by omega, by omega, ?_⟩
    intro i hi hi' hdiv
    have := positionGap hd hdiv
    exfalso
    omega
  · let s : ℕ := if 8 ≤ k then 1 else 0
    have hs : s + 5 < k := by unfold s; split <;> omega
    refine ⟨s, hs, by unfold s; split <;> omega, ?_⟩
    intro i _ hi' hi l hl hd
    rcases positionGap hi hd with he | he | he
    · exact he
    · exact (h ⟨i, by omega, hi⟩).elim
    · exact (h ⟨l, by omega, hd⟩).elim

/-- In a short block there is a triple sharing no prime at least five
with any other position. -/
theorem cleanTriple (a k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 12) :
    ∃ j : ℕ, j + 2 < k ∧ ∀ i : ℕ, j ≤ i → i ≤ j + 2 →
      ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ a + i →
        ∀ l : ℕ, l < k → p ∣ a + l → l = i := by
  by_cases h : k ≤ 5
  · refine ⟨0, by omega, ?_⟩
    intro i _ hi p _ hp hd l hl hd'
    have := positionGap hd hd'
    omega
  obtain ⟨s, hs, hend, hseven⟩ := sixPositions a k (by omega)
  obtain ⟨j, hj, hj', hfive⟩ := avoidFive a s
  refine ⟨j, by omega, ?_⟩
  intro i hi hi' p hp hmin hd l hl hd'
  by_cases h5 : p = 5
  · subst p
    exact (hfive i hi hi' hd).elim
  by_cases h7 : p = 7
  · subst p
    exact hseven i (by omega) (by omega) hd l hl hd'
  have h9 : p ≠ 9 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 9) hp
  have hodd := hp.eq_two_or_odd
  have hlarge : 11 ≤ p := by omega
  have := positionGap hd hd'
  omega

end Erdos137
