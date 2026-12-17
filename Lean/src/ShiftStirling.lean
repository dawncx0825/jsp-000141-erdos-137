import Mathlib.Analysis.SpecialFunctions.Stirling
import MeanHarmonic

namespace Erdos137.Shift
open Real Filter Topology Stirling
noncomputable section

def baseB (X : ℝ) := (⌊X⌋₊:ℝ)*log X - log (⌊X⌋₊.factorial:ℝ)
def baseR (X : ℝ) := harm ⌊X⌋₊ - (⌊X⌋₊:ℝ)/X

lemma log_slope {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a*(log b - log a) ≤ b - a := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rwa [log_div hb.ne' ha.ne',mul_sub a (b/a),mul_div_cancel₀ _ ha.ne',mul_one] at h

lemma baseB_bound {X : ℝ} (hx : 1 ≤ X) :
    |baseB X - X + (log 2 + log X)/2 + log (stirlingSeq ⌊X⌋₊)| ≤ 1/X := by
  let n := ⌊X⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hx' : 0 < X := by linarith
  have hl : (n:ℝ) ≤ X := Nat.floor_le hx'.le
  have hu : X < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hd := Real.log_le_log hp hl
  have h1 := log_slope hp hx'
  have h2 := log_slope hx' hp
  have h3 : log X - log n ≤ 2 / X := by
    rw [le_div_iff₀ hx']
    have h := mul_le_mul_of_nonneg_right (show X ≤ 2*(n:ℝ) by linarith) (sub_nonneg.mpr hd)
    linarith
  change |(n:ℝ)*log X - log (n.factorial:ℝ) - X + (log 2 + log X)/2 + log (stirlingSeq n)| ≤ _
  rw [log_stirlingSeq_formula,Real.log_mul (by norm_num) hp.ne',
    Real.log_div hp.ne' (Real.exp_pos _).ne',Real.log_exp,abs_le]
  have h4 := mul_le_mul_of_nonneg_right hu.le (sub_nonneg.mpr hd)
  rw [show 2/X = 2*(1/X) by ring] at h3
  constructor <;> linarith only [h1,h2,h3,h4]

theorem baseB_limit : Tendsto (fun X => baseB X - X + (log (2*π) + log X)/2)
    atTop (𝓝 0) := by
  have h : Tendsto (fun X => baseB X - X + (log 2 + log X)/2 + log (stirlingSeq ⌊X⌋₊))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) tendsto_id)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
    rw [Real.norm_eq_abs]
    exact baseB_bound hx
  have ht := (tendsto_stirlingSeq_sqrt_pi.log (by positivity)).comp
    (tendsto_nat_floor_atTop (α:=ℝ))
  have hh := (h.sub ht).add_const (log π / 2)
  rw [Real.log_sqrt pi_pos.le,zero_sub,neg_add_cancel] at hh
  refine hh.congr fun X => ?_
  rw [Function.comp_apply,Real.log_mul (by norm_num) pi_ne_zero]
  ring

theorem baseR_limit : Tendsto (fun X => baseR X - log X)
    atTop (𝓝 (Real.eulerMascheroniConstant - 1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop (a:=(3:ℝ)) tendsto_id)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
  have hp : 0 < X := by linarith
  have h1 : (⌊X⌋₊:ℝ)/X ≤ 1 := (div_le_one hp).mpr (Nat.floor_le hp.le)
  have h2 : 1 - 1/X ≤ (⌊X⌋₊:ℝ)/X := by
    field_simp
    linarith [Nat.lt_floor_add_one X]
  have h := abs_le.mp (harm_floor hx)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_abs,id_eq,baseR,abs_le]
  rw [show 3/X = 3*(1/X) by ring]
  rw [show 2/X = 2*(1/X) by ring] at h
  constructor <;> linarith [h.1,h.2]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.baseB_limit
#print axioms Erdos137.Shift.baseR_limit
