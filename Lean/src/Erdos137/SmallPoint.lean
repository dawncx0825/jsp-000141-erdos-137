import Erdos137.Geometry
import Erdos137.SmallGain
import Erdos137.SmallNat

open Real

namespace Erdos137.Beal

private theorem pointLogHalf {R z : ℝ} (hR : 0 < R) (h : R ≤ z^2) :
    log R/2 ≤ log z := by
  have hh := log_le_log hR h
  rw [log_pow] at hh
  norm_num at hh
  linarith

theorem smallPoint (m i u v : ℕ) (hm : 0 < m) (hi : i ≤ m) (h : pointOK m i u v) :
    (v:ℝ)/1000000 ≤ gain (2/25) ((u:ℝ)/1000000) -
      ((u:ℝ)/1000000)*(log (normSq m ((m:ℝ) - i))/2) := by
  let x := (u:ℝ)/1000000
  let R := normSq m ((m:ℝ) - i)
  let L := m^2+4*(m-2*i+(2*i-m))^2
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hR : 0 < R := by
    unfold R normSq
    rw [← Nat.cast_sub hi]
    positivity
  have hL : (L:ℝ) = 4*(m:ℝ)*R := by
    have e : ((↑(m-2*i+(2*i-m)) : ℝ))^2 = ((m:ℝ)-2*i)^2 := by
      rcases le_total (2*i) m with he | he
      · rw [Nat.sub_eq_zero_of_le he, add_zero, Nat.cast_sub he]
        push_cast
        ring
      · rw [Nat.sub_eq_zero_of_le he, zero_add, Nat.cast_sub he]
        push_cast
        ring
    unfold L R normSq
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, e]
    norm_num
    field_simp
    ring
  obtain ⟨hl, hu, hcase⟩ := h
  have hl' : (40000:ℝ) ≤ u := by exact_mod_cast hl
  have hu' : (u:ℝ) ≤ 500000 := by exact_mod_cast hu
  have hlx : (2/25:ℝ)/2 ≤ x := by unfold x; linarith
  have hux : x ≤ 1/2 := by unfold x; linarith
  have hx : 0 < x := by linarith
  change (v:ℝ)/1000000 ≤ gain (2/25) x - x*(log R/2)
  rcases hcase with ⟨hb, hv, hc⟩ | ⟨hb, hv, hc⟩
  · have hb' : (u:ℝ) ≤ 120000 := by exact_mod_cast hb
    have hv' : (v:ℝ)+40000 ≤ u := by exact_mod_cast hv
    have hc' : (L:ℝ)*(u:ℝ)^2 ≤ m*(1000000:ℝ)^2 := by exact_mod_cast hc
    rw [hL] at hc'
    have hz : R ≤ ((1/2)/x)^2 := by
      rw [div_pow, le_div_iff₀ (by positivity : 0 < x^2)]
      apply le_of_mul_le_mul_left _ hm'
      unfold x
      linarith only [hc']
    rw [smallGainLow x R hR hlx hux (by unfold x; linarith)]
    have hvx : (v:ℝ)/1000000 ≤ x - (2/25)/2 := by unfold x; linarith
    linarith only [hvx, mul_le_mul_of_nonneg_left (pointLogHalf hR hz) hx.le]
  · have hb' : (120000:ℝ) ≤ u := by exact_mod_cast hb
    have hv' : (v:ℝ)+160000 ≤ 2*u := by exact_mod_cast hv
    have hc' : 625*(L:ℝ)*(u:ℝ)^4 ≤ 9*m*(1000000:ℝ)^4 := by exact_mod_cast hc
    rw [hL] at hc'
    have hz : R ≤ (3*(2/25)/(4*x^2))^2 := by
      rw [div_pow, le_div_iff₀ (by positivity : 0 < (4*x^2)^2)]
      apply le_of_mul_le_mul_left _ hm'
      unfold x
      linarith only [hc']
    rw [smallGainHigh x R hR hlx hux (by unfold x; linarith)]
    have hvx : (v:ℝ)/1000000 ≤ 2*x - 2*(2/25) := by unfold x; linarith
    linarith only [hvx, mul_le_mul_of_nonneg_left (pointLogHalf hR hz) hx.le]

end Erdos137.Beal
