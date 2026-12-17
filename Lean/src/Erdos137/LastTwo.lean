import Erdos137.SmallReal
import Erdos137.LogBlock

namespace Erdos137.Beal
open Real Finset

def twoBits (m : ℕ) := if m = 12 then 55 else 35

private def twoLevel (m : ℕ) := if m = 12 then 38120 else 24260
private def twoRefund (m : ℕ) := if m = 12 then 247000000 else 321000000

private def twoOK (m : ℕ) (u v D : ℕ → ℕ) : Prop :=
  sweep (fun i => decide (100000 ≤ u i ∧ u i ≤ 190000 ∧ pointOK m i (u i) (v i))) m = true ∧
  sweep (fun p => if 2 ≤ p ∧ factor p = p then
    sweep (fun J => decide (activeCost m p J v ≤ D p ∧
      (m+1 < p^2 → residueCost m p J v ≤ D p))) m else true) m = true ∧
  1840000 ≤ tally v (m+1) ∧
  1840000*twoLevel m + bill m D < tally v (m+1)*twoLevel m + twoRefund m

private instance (m : ℕ) (u v D : ℕ → ℕ) : Decidable (twoOK m u v D) := by
  unfold twoOK
  infer_instance


set_option maxRecDepth 15000 in
set_option maxHeartbeats 9000000 in
private theorem twoTable (m : ℕ) (hm : m = 12 ∨ m = 13) : ∃ u v D, twoOK m u v D := by
  rcases hm with rfl | rfl
  · exact ⟨digits8 124466001335010014416800156508001697730018128200186120001812820016977300156508001441680013350100124466, digits8 88932001070020012833600153016001795460020256400212240002025640017954600153016001283360010700200088932, digits8 2122400000000000000000000000000029149600000000004262440000000000760220015445060000000000000000, by decide +kernel⟩
  · exact ⟨digits8 12200000130121001395930015048800162419001738350018136900181369001738350016241900150488001395930013012100122000, digits8 8400000100242001191860014097600164838001876700020273800202738001876700016483800140976001191860010024200084000, digits8 20273800000000002031860000000000000000000000000028791200000000004221660000000000773632015560700000000000000000, by decide +kernel⟩

private theorem twoScale (m : ℕ) (hm : m = 12 ∨ m = 13) :
    0.762 + 1.84*0.0002 + (twoRefund m:ℝ)/1000000000 ≤ 0.92*log ((m:ℝ)/4) := by
  rcases hm with rfl | rfl
  · have h := (logCert (3/2) (by norm_num) (by norm_num)).1
    norm_num [logLo] at h
    rw [show ((12:ℕ):ℝ)/4 = 2*(3/2) by norm_num, log_mul (by norm_num) (by norm_num)]
    norm_num [twoRefund]
    linarith only [h,log_two_gt_d9]
  · have h := (logCert (13/8) (by norm_num) (by norm_num)).1
    norm_num [logLo] at h
    rw [show ((13:ℕ):ℝ)/4 = 2*(13/8) by norm_num, log_mul (by norm_num) (by norm_num)]
    norm_num [twoRefund]
    linarith only [h,log_two_gt_d9]

private theorem twoHeight (a m : ℕ) (ha : 2^(twoBits m) < a) :
    2^18 < a ∧ (twoLevel m:ℝ)/1000 ≤ log a := by
  have ht := log_le_log (by positivity : (0:ℝ) < 2^(twoBits m))
    (show (2:ℝ)^(twoBits m) ≤ a by exact_mod_cast ha.le)
  rw [log_pow] at ht
  by_cases h : m = 12 <;> norm_num [twoBits, twoLevel, h] at ht ha ⊢ <;>
    exact ⟨by omega, by linarith only [ht,log_two_gt_d9]⟩

theorem twoData (m : ℕ) (hm : m = 12 ∨ m = 13) :
    ∃ u v D : ℕ → ℕ,
      (∀ i ≤ m, 100000 ≤ u i ∧ u i ≤ 190000 ∧ pointOK m i (u i) (v i)) ∧
      ValidLoss m (fun i => (v i:ℝ)/1000000) (fun p => (D p:ℝ)/1000000) ∧
      (∀ a : ℕ, 2^(twoBits m) < a →
    (1-(2/25:ℝ))*(2*log (a+m:ℕ)-log ((m:ℝ)/4)-2*log (2/25:ℝ)) +
      2*(-(1-(2/25:ℝ))*(eulerMascheroniConstant+log (2*π)) -
        (2/25:ℝ)*log (2/25:ℝ) - (1-(2/25:ℝ))*log (1-(2/25:ℝ))) <
    log a * (∑ i ∈ range (m+1), (v i:ℝ)/1000000) -
      (∑ p ∈ Nat.primesLE m, ((D p:ℝ)/1000000)*log p)) := by
  obtain ⟨u,v,D,hv⟩ := twoTable m hm
  have hu : m ≤ 33 := by omega
  refine ⟨u,v,D,fun i hi => of_decide_eq_true (swept hv.1 i hi), ?_, ?_⟩
  · apply smallValid m v D hu
    intro p hp hpm J hJ
    have ht := swept hv.2.1 p hpm
    rw [ite_eq_left (And.intro hp.two_le (factor_prime p hp))] at ht
    exact of_decide_eq_true (swept ht J hJ)
  intro a ha
  have hl : 12 ≤ m := by omega
  have hmp : 0 < (m:ℝ) := by positivity
  refine lt_of_le_of_lt (smallRHS _ _ hmp) ?_
  obtain ⟨ha18,ha'⟩ := twoHeight a m ha
  have hx := (smallHeight a m ha18 hu).2
  have hsum : (∑ i ∈ range (m+1), (v i:ℝ)/1000000) = (tally v (m+1):ℝ)/1000000 := by
    rw [tally_eq, Nat.cast_sum, sum_div]
  rw [hsum]
  have h1 : (1840000:ℝ) ≤ tally v (m+1) := by exact_mod_cast hv.2.2.1
  have h2 : (1840000:ℝ)*twoLevel m + bill m D < (tally v (m+1):ℝ)*twoLevel m + twoRefund m :=
    by exact_mod_cast hv.2.2.2
  linarith only [h2, hx, mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr h1),
    twoScale m hm, billUpper m D hu]

/-- A uniform positive margin after subtracting the two endpoint charges. -/
theorem twoMargin (a m : ℕ) (ha : 2^(twoBits m) < a) (hl : 12 ≤ m) (hu : m ≤ 13)
    (hx : (m+1)^2 < a+m) :
    (1.84:ℝ) < 0.1*(log (block a (m+1)) - log m.factorial - log (primorial m)) -
      2*(0.19*log (a+m : ℕ)) := by
  have ha18 := (twoHeight a m ha).1
  have hH : 12.47 ≤ log (a+m : ℕ) := by
    have h := log_le_log (show (0:ℝ) < 2^18 by norm_num)
      (show (2:ℝ)^18 ≤ (a+m : ℕ) by exact_mod_cast (show 2^18 ≤ a+m by omega))
    rw [log_pow, Nat.cast_ofNat] at h
    linarith [log_two_gt_d9]
  have hfac : m.factorial ≤ (2^6)^m :=
    (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (by omega) _)
  have hf := log_le_log (show (0:ℝ) < m.factorial by exact_mod_cast Nat.factorial_pos m)
    (Nat.cast_le.mpr hfac)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, log_pow, log_pow, Nat.cast_ofNat] at hf
  have hp := log_le_log (show (0:ℝ) < primorial m by exact_mod_cast primorial_pos m)
    (Nat.cast_le.mpr (primorial_le_four_pow m))
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, show (4:ℝ) = 2^2 by norm_num, log_pow,
    Nat.cast_ofNat] at hp
  have hc := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 0.7 by linarith [log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) m)
  have hs := mul_le_mul_of_nonneg_right (show (12:ℝ) ≤ m by exact_mod_cast hl)
    (show 0 ≤ log (a+m : ℕ) - 5.6 by linarith)
  have hb := logBlockLoss a m (by omega) hx
  rw [Nat.cast_add_one] at hb
  linarith only [hb, hH, hf, hp, hc, hs]

end Erdos137.Beal
