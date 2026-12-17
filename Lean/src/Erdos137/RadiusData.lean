import Erdos137.SmallReal
import Erdos137.LogBlock
import Erdos137.RadiusPoint
import Erdos137.RadiusRHS

namespace Erdos137.Beal
open Real Finset

private theorem radiusLevel (a : ℕ) (ha : 2^47 < a) : 32.57 ≤ log a := by
  have ht := log_le_log (by positivity : (0:ℝ) < 2^47)
    (show (2:ℝ)^47 ≤ a by exact_mod_cast ha.le)
  rw [log_pow, Nat.cast_ofNat] at ht
  linarith only [ht, log_two_gt_d9]

private theorem radiusStability (H F P B : ℝ) (hH : 32.57 ≤ H)
    (hf : F ≤ 29*log 2) (hp : P ≤ 12*(2*log 2)) (hb : 13*H-1 ≤ B) :
    2*(1-(3/32:ℝ)) < 0.12*(B-F-P) - 2*(0.22*H) := by
  linarith [log_two_lt_d9]

theorem radiusMargin (a : ℕ) (ha : 2^47 < a) :
    2*(1-(3/32:ℝ)) < 0.12*(log (block a 13) - log (Nat.factorial 12) -
      log (primorial 12)) - 2*(0.22*log (a+12:ℕ)) := by
  have hH := radiusLevel (a+12) (by omega)
  have hf := log_le_log (show (0:ℝ) < Nat.factorial 12 by exact_mod_cast Nat.factorial_pos 12)
    (Nat.cast_le.mpr (show Nat.factorial 12 ≤ 2^29 by decide +kernel))
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_ofNat] at hf
  have hp := log_le_log (show (0:ℝ) < primorial 12 by exact_mod_cast primorial_pos 12)
    (Nat.cast_le.mpr (primorial_le_four_pow 12))
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, show (4:ℝ) = 2^2 by norm_num, log_pow,
    Nat.cast_ofNat, Nat.cast_ofNat] at hp
  have hb := logBlockLoss a 12 (by omega) (by omega)
  change (13:ℝ)*log (a+12:ℕ) - 1 ≤ log (block a 13) at hb
  exact radiusStability _ _ _ _ hH hf hp hb

private def radiusTests (u v D : ℕ → ℕ) : Prop :=
  sweep (fun i => decide (radiusOK i (u i) (v i))) 12 = true ∧
  sweep (fun p => if 2 ≤ p ∧ factor p = p then
    sweep (fun J => decide (activeCost 12 p J v ≤ D p ∧
      (13 < p^2 → residueCost 12 p J v ≤ D p))) 12 else true) 12 = true ∧
  tally v 13 = 1920000 ∧ bill 12 D = 3723606429

private instance (u v D : ℕ → ℕ) : Decidable (radiusTests u v D) := by
  unfold radiusTests
  infer_instance

set_option maxRecDepth 15000 in
set_option maxHeartbeats 9000000 in
private theorem radiusTable : ∃ u v D, radiusTests u v D := by
  exact ⟨digits8 121626001410220015352100168726001863460020319600210877002031960018634600168726001535210014102200121626,
    digits8 74751000945440011954200149952001851920021889200234254002188920018519200149952001195420009454400074751,
    digits8 2342540000000000000000000000000029364300000000004233420000000000758861015488000000000000000000,
    by decide +kernel⟩

theorem radiusData :
    ∃ u v D : ℕ → ℕ,
      (∀ i ≤ 12, radiusOK i (u i) (v i)) ∧
      ValidLoss 12 (fun i => (v i:ℝ)/1000000) (fun p => (D p:ℝ)/1000000) ∧
      (∀ a : ℕ, 2^47 < a →
    (1-(3/32:ℝ))*(2*log (a+12:ℕ)-log (5/2)-2*log (3/32:ℝ)) +
      2*(-(1-(3/32:ℝ))*(eulerMascheroniConstant+log (2*π)) -
        (3/32:ℝ)*log (3/32:ℝ) - (1-(3/32:ℝ))*log (1-(3/32:ℝ))) <
    log a * (∑ i ∈ range 13, (v i:ℝ)/1000000) -
      (∑ p ∈ Nat.primesLE 12, ((D p:ℝ)/1000000)*log p)) := by
  obtain ⟨u,v,D,hv⟩ := radiusTable
  refine ⟨u,v,D,fun i hi => of_decide_eq_true (swept hv.1 i hi), ?_, ?_⟩
  · apply smallValid 12 v D (by decide)
    intro p hp hpm J hJ
    have ht := swept hv.2.1 p hpm
    rw [ite_eq_left (And.intro hp.two_le (factor_prime p hp))] at ht
    exact of_decide_eq_true (swept ht J hJ)
  intro a ha
  refine lt_of_le_of_lt (radiusRHS _) ?_
  have hx := (smallHeight a 12 (by omega) (by decide)).2
  have hsum : (∑ i ∈ range 13, (v i:ℝ)/1000000) = (1920000:ℝ)/1000000 := by
    rw [← sum_div, ← Nat.cast_sum, ← tally_eq, hv.2.2.1, Nat.cast_ofNat]
  rw [hsum]
  have hb := billUpper 12 D (by decide)
  rw [hv.2.2.2, Nat.cast_ofNat] at hb
  linarith only [hx, hb, radiusLevel a ha]

end Erdos137.Beal
