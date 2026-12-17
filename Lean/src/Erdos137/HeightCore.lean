import Erdos137.HeightTable

namespace Erdos137

/- The cube part coprime to six has base strictly below 2^15. -/
set_option exponentiation.threshold 800 in
theorem coreBound (ht : HeightInput) (a t : ℕ) (ha : 1 ≤ a) (h : Restricted a)
    (ht1 : t ≠ 0) (ht2 : t.Coprime 6) (ht3 : t^3 ∣ a+1) :
    t < 32768 ∧ (a+1 < 2^44 ∨ ((a+1)^2*t^3)^5 ≤
      2^(cap ((a+1).factorization 2) ((a+1).factorization 3))) := by
  have hle := Nat.le_of_dvd (show 0 < a+1 by omega) ht3
  by_cases hbig : 2^44 ≤ a+1
  · have hw := weightedCenter ht a ha h t ht1 ht2 ht3 hbig
    refine ⟨?_, Or.inr hw⟩
    by_contra! hu
    have h3 : 32768^3 ≤ t^3 := Nat.pow_le_pow_left hu 3
    have hn : 32768^3 ≤ a+1 := h3.trans hle
    have hu' : (((32768:ℕ)^3)^2 * 32768^3)^5 ≤ 2^671 :=
      (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) h3) 5).trans
        (hw.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (cap_le _ _)))
    exact (by decide : ¬ (((32768:ℕ)^3)^2 * 32768^3)^5 ≤ 2^671) hu'
  · refine ⟨?_, Or.inl (by omega)⟩
    by_contra! hu
    exact hbig (((by decide : (2:ℕ)^44 ≤ 32768^3).trans (Nat.pow_le_pow_left hu 3)).trans hle)

end Erdos137

#print axioms Erdos137.coreBound
