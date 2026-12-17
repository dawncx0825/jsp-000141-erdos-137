import Erdos137.MidNat
import Erdos137.LogBlock
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos137.Beal
open Real

theorem midLoss (a m d e w : ℕ) (ha : 1 ≤ a) (hx : (m+1)^2 < a+m)
    (hv : verified m d e w) :
    ((m+1:ℕ):ℝ)*log (a+m:ℕ) - (1+0.694*w) ≤
      log (block a (m+1)) - log m.factorial - log (primorial m) := by
  have h : m.factorial * primorial m ≤ 2^w :=
    (Nat.mul_le_mul_left _ (primBound m)).trans hv.2.2.2.1
  have hf := Nat.factorial_pos m
  have hp := primorial_pos m
  have hl := log_le_log (show (0:ℝ) < (m.factorial:ℝ) * primorial m by positivity)
    (show (m.factorial:ℝ) * primorial m ≤ (2:ℝ)^w by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity), log_pow] at hl
  linarith [logBlockLoss a m ha hx,
    mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith [log_two_lt_d9])
      (Nat.cast_nonneg (α := ℝ) w)]

set_option maxHeartbeats 1600000 in
theorem midEstimates (m d e w : ℕ) (hm : 34 ≤ m) (hv : verified m d e w)
    (H q : ℝ) (hH : 12.47 ≤ H) (hq : q = 1/(4*d)) :
    2*(1-q) < 2*q*(((m+1:ℕ):ℝ)*H - (1+0.694*w) - 2*H) ∧
    (1-q)*(2*H+4.16+((d:ℝ)^2/m-1))-3.8 <
      H*(q*(2*((m+1:ℕ):ℝ)+e*0.693)) - (q*(2.82+((d:ℝ)^2/m-1)))*(1+0.694*w) := by
  obtain ⟨hd,_,_,_,hs,ht,hg⟩ := hv
  have hp : 0 < (m : ℝ) := by positivity
  have hd' : 0 < (d : ℝ) := by positivity
  have hn : 34 ≤ (m : ℝ) := by exact_mod_cast hm
  have hs' : 2000*(4*(d:ℝ)) < 2000*(m+1:ℝ)+693*e+2000 := by exact_mod_cast hs
  have ht' : 1000+694*(w:ℝ)+1000*(4*d)+24940 < (m+1:ℝ)*12470+1000 := by exact_mod_cast ht
  have hg' : (182*(m:ℝ)+100*(d:ℝ)^2)*(1000+694*w)+4*d*1000*(2810*m+100*(d:ℝ)^2) <
      (2000*(m+1:ℝ)+693*e)*1247*m + 4*d*380000*m + 1000*(2810*m+100*(d:ℝ)^2) := by
    exact_mod_cast hg
  rw [hq, Nat.cast_add, Nat.cast_one]
  constructor
  · field_simp
    linarith only [ht',mul_nonneg (by linarith : 0 ≤ (m:ℝ)-1) (sub_nonneg.mpr hH)]
  · have h := mul_nonneg (sub_nonneg.mpr hs'.le) (sub_nonneg.mpr hH)
    field_simp
    linarith only [hg',mul_nonneg h hp.le]

end Erdos137.Beal
