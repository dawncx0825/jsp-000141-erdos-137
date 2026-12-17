import Erdos137.HeightCoeffs

namespace Erdos137.Mixed
open Real

noncomputable def pointHeight (n : ℕ) :=
  let h := log ((n:ℝ) + √((n:ℝ)^2-1))/12
  h + log (1+exp (-4*h))/2

private theorem smallExp (x : ℝ) (hx : 2^44 ≤ x) :
    exp (-4*(log x/12)) ≤ 0.00009 := by
  have hp : 0 < x := by linarith
  have he : exp (-4*(log x/12)) ^ 3 = x⁻¹ := by
    rw [← Real.exp_nat_mul,show (↑(3:ℕ):ℝ) * (-4*(log x/12)) = -log x by norm_num; ring,
      Real.exp_neg,Real.exp_log hp]
  by_contra! ht
  have hlt := pow_lt_pow_left₀ ht (by norm_num) (by decide : (3:ℕ) ≠ 0)
  rw [he] at hlt
  have hu := one_div_le_one_div_of_le (by norm_num) hx
  rw [one_div,one_div] at hu
  linarith only [hlt,hu]

theorem height_upper (n : ℕ) (hb : 2^44 ≤ n) :
    2 * pointHeight n ≤ (log n + log 2)/6 + 0.00009 := by
  have hn : (2:ℝ)^44 ≤ n := by exact_mod_cast hb
  have hp : 0 < (n:ℝ) := by linarith
  have hlo : 2^44 ≤ (n:ℝ)+√((n:ℝ)^2-1) := by linarith [Real.sqrt_nonneg ((n:ℝ)^2-1)]
  have hi : (n:ℝ)+√((n:ℝ)^2-1) ≤ (n:ℝ)*2 := by
    have : √((n:ℝ)^2-1) ≤ (n:ℝ) := (Real.sqrt_le_iff.mpr ⟨hp.le,by linarith⟩)
    linarith
  have he := Real.log_le_log (by positivity) hi
  rw [log_mul hp.ne' (by norm_num)] at he
  have hs := smallExp _ hlo
  unfold pointHeight
  dsimp only
  linarith only [he,hs,Real.log_le_sub_one_of_pos
    (show 0 < 1+exp (-4*(log ((n:ℝ)+√((n:ℝ)^2-1))/12)) by positivity)]

/-- The wedge bound and the largest multiplier 1/4 suffice for each
flag, even at the bottom of the range. -/
theorem stability_numeric (n : ℕ) (hb : 2^44 ≤ n) :
    (pointHeight n + log 2/2)/4 < ((11/50) * (log n - log 2 - log 3))/2 := by
  have hn : (2:ℝ)^44 ≤ n := by exact_mod_cast hb
  have hh := log_le_log (by norm_num) hn
  rw [log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh,height_upper n hb,log_two_gt_d9,log_three_lt_d9]

end Erdos137.Mixed
#print axioms Erdos137.Mixed.stability_numeric
