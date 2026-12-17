import Erdos137.Reduction

open Real

namespace Erdos137.Beal

private theorem radiusGainLow (x R : ℝ) (_hR : 0 < R) (hl : (3/32 : ℝ)/2 ≤ x)
    (hu : x ≤ 1/2) (hb : x ≤ 3*(3/32 : ℝ)/2) :
    gain (3/32) x - x*(log R/2) =
      x*(1 + log ((1/2)/x) - log R/2) - (3/32)/2 := by
  have hq : (0 : ℝ) < 3/32 := by norm_num
  rw [gain, clipInterior (x := x) (a := 1/2) hq (by norm_num) (by linarith) hu,
    clipFlat (x := x) (a := 3/2) hq (by norm_num) (by norm_num) (by linarith)]
  ring

private theorem radiusGainHigh (x R : ℝ) (_hR : 0 < R) (hl : (3/32 : ℝ)/2 ≤ x)
    (hu : x ≤ 1/2) (hb : 3*(3/32 : ℝ)/2 ≤ x) :
    gain (3/32) x - x*(log R/2) =
      2*x - 2*(3/32) + x*(log (3*(3/32)/(4*x^2)) - log R/2) := by
  have hq : (0 : ℝ) < 3/32 := by norm_num
  have hx : 0 < x := by linarith
  have he : 3*(3/32 : ℝ)/(4*x^2) = ((1/2)/x)*((3/2)/x)*(3/32) := by
    field_simp
    ring
  rw [gain, clipInterior (x := x) (a := 1/2) hq (by norm_num) (by linarith) hu,
    clipInterior (x := x) (a := 3/2) hq (by norm_num) (by linarith) (by linarith),
    he, log_mul (by positivity) hq.ne', log_mul (by positivity) (by positivity)]
  ring

/-- Integer conditions for the two ranges cut at x = 3q/2. Here
25 + 4 (6-i)² is ten times the squared norm of the flag. -/
def radiusOK (i u v : ℕ) : Prop :=
  120000 ≤ u ∧ u ≤ 220000 ∧
  ((u ≤ 140625 ∧ v+46875 ≤ u ∧ 4*(25+4*(6-i+(i-6))^2)*u^2 ≤ 10*1000000^2) ∨
   (140625 ≤ u ∧ v+187500 ≤ 2*u ∧ 16384*(25+4*(6-i+(i-6))^2)*u^4 ≤ 810*1000000^4))

instance (i u v : ℕ) : Decidable (radiusOK i u v) := by
  unfold radiusOK
  infer_instance

private theorem radiusLogHalf {R z : ℝ} (hR : 0 < R) (h : R ≤ z^2) :
    log R/2 ≤ log z := by
  have hh := log_le_log hR h
  rw [log_pow] at hh
  norm_num at hh
  linarith

theorem radiusPoint (i u v : ℕ) (hi : i ≤ 12) (h : radiusOK i u v) :
    (v:ℝ)/1000000 ≤ gain (3/32) ((u:ℝ)/1000000) -
      ((u:ℝ)/1000000)*(log ((5:ℝ)/2 + (12-(i:ℝ)-6)^2/(5/2))/2) := by
  let x := (u:ℝ)/1000000
  let R := (5:ℝ)/2 + (12-(i:ℝ)-6)^2/(5/2)
  let L := 25+4*(6-i+(i-6))^2
  have hR : 0 < R := by
    unfold R
    rw [← Nat.cast_ofNat (R := ℝ) (n := 12), ← Nat.cast_sub hi]
    positivity
  have hL : (L:ℝ) = 10*R := by
    unfold L R
    rcases le_total i 6 with he | he
    · rw [Nat.sub_eq_zero_of_le he, add_zero]
      push_cast [Nat.cast_sub he]
      ring
    · rw [Nat.sub_eq_zero_of_le he, zero_add]
      push_cast [Nat.cast_sub he]
      ring
  obtain ⟨hl, hu, hcase⟩ := h
  have hl' : (120000:ℝ) ≤ u := by exact_mod_cast hl
  have hu' : (u:ℝ) ≤ 220000 := by exact_mod_cast hu
  have hlx : (3/32:ℝ)/2 ≤ x := by unfold x; linarith
  have hux : x ≤ 1/2 := by unfold x; linarith
  have hx : 0 < x := by linarith
  change (v:ℝ)/1000000 ≤ gain (3/32) x - x*(log R/2)
  rcases hcase with ⟨hb, hv, hc⟩ | ⟨hb, hv, hc⟩
  · have hb' : (u:ℝ) ≤ 140625 := by exact_mod_cast hb
    have hv' : (v:ℝ)+46875 ≤ u := by exact_mod_cast hv
    have hc' : 4*(L:ℝ)*(u:ℝ)^2 ≤ 10*(1000000:ℝ)^2 := by exact_mod_cast hc
    rw [hL] at hc'
    have hz : R ≤ ((1/2)/x)^2 := by
      rw [div_pow, le_div_iff₀ (by positivity : 0 < x^2)]
      unfold x
      linarith only [hc']
    rw [radiusGainLow x R hR hlx hux (by unfold x; linarith)]
    have hvx : (v:ℝ)/1000000 ≤ x - (3/32)/2 := by unfold x; linarith
    linarith only [hvx, mul_le_mul_of_nonneg_left (radiusLogHalf hR hz) hx.le]
  · have hb' : (140625:ℝ) ≤ u := by exact_mod_cast hb
    have hv' : (v:ℝ)+187500 ≤ 2*u := by exact_mod_cast hv
    have hc' : 16384*(L:ℝ)*(u:ℝ)^4 ≤ 810*(1000000:ℝ)^4 := by exact_mod_cast hc
    rw [hL] at hc'
    have hz : R ≤ (3*(3/32)/(4*x^2))^2 := by
      rw [div_pow, le_div_iff₀ (by positivity : 0 < (4*x^2)^2)]
      unfold x
      linarith only [hc']
    rw [radiusGainHigh x R hR hlx hux (by unfold x; linarith)]
    have hvx : (v:ℝ)/1000000 ≤ 2*x - 2*(3/32) := by unfold x; linarith
    linarith only [hvx, mul_le_mul_of_nonneg_left (radiusLogHalf hR hz) hx.le]

end Erdos137.Beal

open Erdos137.Beal in
example :
  radiusOK 0 121626 74751 ∧
  radiusOK 1 141022 94544 ∧
  radiusOK 2 153521 119542 ∧
  radiusOK 3 168726 149952 ∧
  radiusOK 4 186346 185192 ∧
  radiusOK 5 203196 218892 ∧
  radiusOK 6 210877 234254 ∧
  radiusOK 7 203196 218892 ∧
  radiusOK 8 186346 185192 ∧
  radiusOK 9 168726 149952 ∧
  radiusOK 10 153521 119542 ∧
  radiusOK 11 141022 94544 ∧
  radiusOK 12 121626 74751 := by decide +kernel
