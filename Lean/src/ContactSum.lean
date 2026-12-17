import ContactBase

namespace Erdos137.Mixed
open Real MeasureTheory Set
noncomputable section

/-- Sum over nonzero positive shift differences divisible by the residue degree.
The larger frequency is taken first, so there is no extra factor two. -/
def baseContact (p f e : ℕ) : ℝ :=
  log p / e * ∑' j : ℕ, ∑ s ∈ Finset.range 4,
    slotOverlap p ((p:ℝ)^(f*(j+1))) s

theorem baseContact_eq (p f e : ℕ) (hp : p.Prime) (hf : 0 < f) :
    baseContact p f e =
      log p / e * (overlap ((p:ℝ)^f) + overlap ((p:ℝ)^(f*2)) + overlap ((p:ℝ)^(f*3))) := by
  have h₂ : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hz (j : ℕ) (hj : j ∉ Finset.range 3) : overlap ((p:ℝ)^(f*(j+1))) = 0 := by
    rw [Finset.mem_range] at hj
    have hk : 4 ≤ f*(j+1) := le_trans (by omega : 4 ≤ j+1) (Nat.le_mul_of_pos_left _ hf)
    have h4 : (2:ℝ)^4 ≤ (p:ℝ)^(f*(j+1)) :=
      (pow_le_pow_left₀ (by norm_num) h₂ _).trans (pow_le_pow_right₀ (by linarith) hk)
    exact overlap_cutoff (by linarith)
  unfold baseContact
  have hpow (k : ℕ) := pow_pos (show 0 < (p:ℝ) by linarith) k
  simp only [slotOverlap_sum h₂ (hpow _)]
  rw [tsum_eq_sum hz]
  simp [Finset.sum_range_succ]

theorem baseContact_contact (p f e : ℕ) (hp : p.Prime) (hf : 0 < f)
    (hr : p = 2 ∨ p = 3 → f = 1 ∧ e = 2) (hi : p = 5 ∨ p = 7 → 2 ≤ f) :
    baseContact p f e = contact p := by
  rw [baseContact_eq _ _ _ hp hf]
  by_cases h : p = 2 ∨ p = 3
  · obtain ⟨rfl,rfl⟩ := hr h
    rcases h with rfl | rfl
    · norm_num
      exact contact_two
    · norm_num
      rw [overlap_cutoff (by norm_num : (25:ℝ) ≤ 3*9),
        overlap_cutoff (by norm_num : (25:ℝ) ≤ 3*27), add_zero, add_zero]
      exact contact_three
  · have hz (k : ℕ) (hk : 0 < k) : overlap ((p:ℝ)^(f*k)) = 0 := by
      apply overlap_cutoff
      have hle : 25 ≤ 3*p^(f*k) := by
        by_contra! ht
        exact h ((ratios p f k hp hf hk hi ht).imp And.left And.left)
      exact_mod_cast hle
    have h1 := hz 1 (by decide)
    rw [mul_one] at h1
    simp [h1, hz 2 (by decide), hz 3 (by decide), contact, mt Or.inl h, mt Or.inr h]

end
end Erdos137.Mixed
#print axioms Erdos137.Mixed.baseContact_contact
