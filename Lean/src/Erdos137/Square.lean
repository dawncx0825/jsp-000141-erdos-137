import Erdos137.Ratio
import Erdos137.LogBounds
import Erdos137.SmallBox

namespace Erdos137
open Real

/-- A restricted Sylvester–Schur theorem sufficient for the large-start case.
Here X is the final term of the block. -/
theorem largePrimeChoose (X k : ℕ) (hx : 262144 ≤ X)
    (hk : 2*k ≤ X) (hs : X ≤ k^2) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ X.choose k := by
  by_contra he
  have smooth : ∀ p : ℕ, p.Prime → p ∣ X.choose k → p ≤ k := by
    intro p hp hd
    exact le_of_not_gt fun hl => he ⟨p,hp,hl,hd⟩
  have hk' : 4 ≤ k := by nlinarith
  have kp : 0 < (k : ℝ) := by positivity
  let m := min k (X/3)
  have hm : (m : ℝ) ≤ k := by exact_mod_cast (min_le_left k (X/3))
  have hm' : 3*(m : ℝ) ≤ X := by
    exact_mod_cast (show 3*m ≤ X by unfold m; omega)
  by_cases h : X ≤ 128*k
  · have cut : ∀ p : ℕ, X.sqrt < p → X < p^(1+1) :=
      fun _ hp => Nat.sqrt_lt'.mp hp
    have hu := ratioBound X k X.sqrt 1 (by omega) hk hk' smooth cut
    rw [Nat.cast_one, mul_one] at hu
    have hr := ratioCost X k m kp (by exact_mod_cast hk) (by exact_mod_cast h) hm hm'
    exact (not_lt_of_ge hr) (hu.trans_le (add_le_add_left (smallPrimesCost X hx) _))
  · have cut : ∀ p : ℕ, k.sqrt < p → X < p^(3+1) := by
      intro p hp
      have he : k < p^2 := Nat.sqrt_lt'.mp hp
      rw [show p^(3+1) = (p^2)^2 by ring]
      exact hs.trans_lt (Nat.pow_lt_pow_left he (by decide))
    have hu := ratioBound X k k.sqrt 3 (by omega) hk hk' smooth cut
    have hr := dyadic X k kp 6 (by norm_num; exact_mod_cast (by omega : 128*k ≤ X))
    have hm2 := mul_le_mul_of_nonneg_right hm (log_pos (by norm_num : (1:ℝ)<2)).le
    have hpos := mul_pos kp (log_pos (by norm_num : (1:ℝ)<2))
    norm_num at hu hr
    unfold m at hm2
    norm_num at hm2
    linarith [largeRatioCost X k hx hs]

/-- The starting point is unrestricted. -/
theorem belowSquare (a k : ℕ) (ha : 1 ≤ a) (hk : 3 ≤ k)
    (hs : a+k-1 ≤ k^2) : HasSimple (block a k) := by
  by_cases hb : a ≤ 2^18
  · exact boundedStart a k ha hb hk
  by_cases hn : a+k-1 ≤ 2*k
  · exact near a k ha hk hn
  obtain ⟨p,hp,hl,hd⟩ := largePrimeChoose (a+k-1) k (by omega) (by omega) hs
  exact simple_below_square a k ha hs ⟨p,hp,hl,hd.trans (block_choose a k _ ha rfl)⟩

theorem counterexampleRegion (n k : ℕ) (hk : 3 ≤ k)
    (h : Powerful (∏ x ∈ Finset.Ioc n (n+k), x)) :
    2^18 ≤ n ∧ k^2 < n+k := by
  rw [← block_Ioc] at h
  constructor
  · by_contra! he
    exact (simple_iff _).mp (boundedStart (n+1) k (by omega) (by omega) hk) h
  · by_contra! he
    exact (simple_iff _).mp (belowSquare (n+1) k (by omega) hk (by omega)) h

end Erdos137
