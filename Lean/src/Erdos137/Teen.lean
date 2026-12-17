import Erdos137.SmallReal
import Erdos137.LogBlock

namespace Erdos137.Beal
open Real Finset

private def teenOK (m : ℕ) (u v D : ℕ → ℕ) : Prop :=
  sweep (fun i => decide (70000 ≤ u i ∧ u i ≤ 180000 ∧ pointOK m i (u i) (v i))) m = true ∧
  sweep (fun p => if 2 ≤ p ∧ factor p = p then
    sweep (fun J => decide (activeCost m p J v ≤ D p ∧
      (m+1 < p^2 → residueCost m p J v ≤ D p))) m else true) m = true ∧
  1840000 ≤ tally v (m+1) ∧
  1840000*18000 + bill m D < tally v (m+1)*18000 + 387000000

private instance (m : ℕ) (u v D : ℕ → ℕ) : Decidable (teenOK m u v D) := by
  unfold teenOK
  infer_instance


set_option maxRecDepth 15000 in
set_option maxHeartbeats 9000000 in
private theorem teenTable (m : ℕ) (hm : m = 14 ∨ m = 15) : ∃ u v D, teenOK m u v D := by
  rcases hm with rfl | rfl
  · exact ⟨digits8 1195220012712100135616001453240015604600166870001756050017908400175605001668700015604600145324001356160012712100119522, digits8 795220009424200111232001306480015209200173740001912100019816800191210001737400015209200130648001112320009424200079522, digits8 19816800000000002101700000000000000000000000000035721200000000004206320000000000780570016343340000000000000000, by decide +kernel⟩
  · exact ⟨digits8 115470001244320013211400140838001505020016056100169610001752480017524800169610001605610015050200140838001321140012443200115470, digits8 75470000888640010422800121676001410040016112200179220001904960019049600179220001611220014100400121676001042280008886400075470, digits8 19049600000000002164740000000000000000000000000035483000000000004731840000000000856482016302820000000000000000, by decide +kernel⟩

private theorem teenScale (m : ℕ) (hl : 14 ≤ m) : (1.25:ℝ) ≤ log ((m:ℝ)/4) := by
  have h := (logCert (7/4) (by norm_num) (by norm_num)).1
  norm_num [logLo] at h
  have hm : (14:ℝ) ≤ m := by exact_mod_cast hl
  have h' := log_le_log (show (0:ℝ) < 2*(7/4) by norm_num)
    (show (2:ℝ)*(7/4) ≤ (m:ℝ)/4 by linarith)
  rw [log_mul (by norm_num) (by norm_num)] at h'
  linarith only [h,h',log_two_gt_d9]

theorem teenData (m : ℕ) (hm : m = 14 ∨ m = 15) :
    ∃ u v D : ℕ → ℕ,
      (∀ i ≤ m, 70000 ≤ u i ∧ u i ≤ 180000 ∧ pointOK m i (u i) (v i)) ∧
      ValidLoss m (fun i => (v i:ℝ)/1000000) (fun p => (D p:ℝ)/1000000) ∧
      (∀ a : ℕ, 2^26 < a →
    (1-(2/25:ℝ))*(2*log (a+m:ℕ)-log ((m:ℝ)/4)-2*log (2/25:ℝ)) +
      2*(-(1-(2/25:ℝ))*(eulerMascheroniConstant+log (2*π)) -
        (2/25:ℝ)*log (2/25:ℝ) - (1-(2/25:ℝ))*log (1-(2/25:ℝ))) <
    log a * (∑ i ∈ range (m+1), (v i:ℝ)/1000000) -
      (∑ p ∈ Nat.primesLE m, ((D p:ℝ)/1000000)*log p)) := by
  obtain ⟨u,v,D,hv⟩ := teenTable m hm
  have hu : m ≤ 33 := by omega
  refine ⟨u,v,D,fun i hi => of_decide_eq_true (swept hv.1 i hi), ?_, ?_⟩
  · apply smallValid m v D hu
    intro p hp hpm J hJ
    have ht := swept hv.2.1 p hpm
    rw [ite_eq_left (And.intro hp.two_le (factor_prime p hp))] at ht
    exact of_decide_eq_true (swept ht J hJ)
  intro a ha
  have hl : 14 ≤ m := by omega
  have hmp : 0 < (m:ℝ) := by positivity
  refine lt_of_le_of_lt (smallRHS _ _ hmp) ?_
  have hx := (smallHeight a m (by omega) hu).2
  have ha' : (18:ℝ) ≤ log a := by
    have ht := log_le_log (by norm_num : (0:ℝ) < 2^26)
      (show (2:ℝ)^26 ≤ a by exact_mod_cast ha.le)
    rw [log_pow, Nat.cast_ofNat] at ht
    linarith [log_two_gt_d9]
  have hsum : (∑ i ∈ range (m+1), (v i:ℝ)/1000000) = (tally v (m+1):ℝ)/1000000 := by
    rw [tally_eq, Nat.cast_sum, sum_div]
  rw [hsum]
  have h1 : (1840000:ℝ) ≤ tally v (m+1) := by exact_mod_cast hv.2.2.1
  have h2 : (1840000:ℝ)*18000 + bill m D < (tally v (m+1):ℝ)*18000 + 387000000 :=
    by exact_mod_cast hv.2.2.2
  linarith only [h2, hx, mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr h1),
    teenScale m hl, billUpper m D hu]

/-- A uniform positive margin after subtracting the two endpoint charges. -/
theorem teenMargin (a m : ℕ) (ha : 2^26 < a) (hl : 14 ≤ m) (hu : m ≤ 15)
    (hx : (m+1)^2 < a+m) :
    (1.84:ℝ) < 0.07*(log (block a (m+1)) - log m.factorial - log (primorial m)) -
      2*(0.18*log (a+m : ℕ)) := by
  have hH : 12.47 ≤ log (a+m : ℕ) := by
    have h := log_le_log (show (0:ℝ) < 2^26 by norm_num)
      (show (2:ℝ)^26 ≤ (a+m : ℕ) by exact_mod_cast (show 2^26 ≤ a+m by omega))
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
  have hs := mul_le_mul_of_nonneg_right (show (14:ℝ) ≤ m by exact_mod_cast hl)
    (show 0 ≤ log (a+m : ℕ) - 5.6 by linarith)
  have hb := logBlockLoss a m (by omega) hx
  rw [Nat.cast_add_one] at hb
  linarith only [hb, hH, hf, hp, hc, hs]

end Erdos137.Beal
