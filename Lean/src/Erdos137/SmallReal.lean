import Erdos137.SmallCheck
import Erdos137.SmallRHS

namespace Erdos137.Beal
open Real Finset

theorem billUpper (m : ℕ) (D : ℕ → ℕ) (hu : m ≤ 33) :
    (∑ p ∈ Nat.primesLE m, ((D p : ℝ)/1000000)*log p) ≤ (bill m D : ℝ)/1000000000 := by
  rw [bill, tally_eq, Nat.cast_sum, Finset.sum_div]
  have hs : Nat.primesLE m ⊆ range (m+1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity))
  apply sum_le_sum
  intro p hp
  obtain ⟨hpm,hpr⟩ := Nat.mem_primesLE.mp hp
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (priceBound p hpr (hpm.trans hu))
    (show (0:ℝ) ≤ (D p:ℝ)/1000000 by positivity)) ?_
  exact le_of_eq (by ring)

theorem smallHeight (a m : ℕ) (ha : 2^18 < a) (hu : m ≤ 33) :
    12.47 ≤ log a ∧ log (a+m:ℕ) ≤ log a + 0.0002 := by
  have ha' : (2:ℝ)^18 ≤ a := by exact_mod_cast ha.le
  have hp : (0:ℝ) < a := by linarith
  have ht := log_le_log (by norm_num : (0:ℝ) < 2^18) ha'
  rw [log_pow, Nat.cast_ofNat] at ht
  refine ⟨by linarith [log_two_gt_d9],?_⟩
  have hx : (0:ℝ) < (a+m:ℕ) := by positivity
  have h := log_le_sub_one_of_pos (div_pos hx hp)
  rw [log_div hx.ne' hp.ne'] at h
  have hd : ((a+m:ℕ):ℝ)/a ≤ 1.0002 := by
    rw [div_le_iff₀ hp, Nat.cast_add]
    linarith [show (m:ℝ) ≤ 33 by exact_mod_cast hu]
  linarith

theorem smallStrict (a m : ℕ) (ha : 2^18 < a) (hl : 16 ≤ m) (hu : m ≤ 33)
    (u v D : ℕ → ℕ) (hv : shortOK m u v D) :
    (1-(2/25:ℝ))*(2*log (a+m:ℕ)-log ((m:ℝ)/4)-2*log (2/25:ℝ)) +
      2*(-(1-(2/25:ℝ))*(eulerMascheroniConstant+log (2*π)) -
        (2/25:ℝ)*log (2/25:ℝ) - (1-(2/25:ℝ))*log (1-(2/25:ℝ))) <
    log a * (∑ i ∈ range (m+1), (v i:ℝ)/1000000) -
      (∑ p ∈ Nat.primesLE m, ((D p:ℝ)/1000000)*log p) := by
  have hm : 0 < (m:ℝ) := by positivity
  refine lt_of_le_of_lt (smallRHS _ _ hm) ?_
  obtain ⟨ha',hx⟩ := smallHeight a m ha hu
  have hsum : (∑ i ∈ range (m+1), (v i:ℝ)/1000000) = (tally v (m+1):ℝ)/1000000 := by
    rw [tally_eq, Nat.cast_sum, sum_div]
  rw [hsum]
  have h1 : (1840000:ℝ) ≤ tally v (m+1) := by exact_mod_cast hv.2.2.1
  have h2 : (1840000:ℝ)*12470 + bill m D < (tally v (m+1):ℝ)*12470 + 512000000 :=
    by exact_mod_cast hv.2.2.2
  linarith only [h2, hx, mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr h1),
    scaleBound m hl, billUpper m D hu]

end Erdos137.Beal
