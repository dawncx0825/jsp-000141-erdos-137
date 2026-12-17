import ShiftCos

namespace Erdos137.Shift
open MeasureTheory Real Filter Topology Set
noncomputable section

def primitive (a t : ℝ) :=
  if t = 0 then -log a else log t - log (1-exp (-t)) - log (t^2+a^2)/2

theorem primitive_deriv (a : ℝ) (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
    HasDerivAt (primitive a) (row a t) t := by
  have hp : 0 < t := ht
  have hn := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp))).ne'
  have he := (Real.hasDerivAt_log hp.ne').sub
    ((((hasDerivAt_neg t).exp).const_sub 1).log hn)
  have h := he.sub (((((hasDerivAt_id' t).pow 2).add_const (a^2)).log
    (show t^2+a^2 ≠ 0 by positivity)).div_const 2)
  have heq : primitive a =ᶠ[𝓝 t] fun x => log x - log (1-exp (-x)) - log (x^2+a^2)/2 := by
    filter_upwards [lt_mem_nhds hp] with x hx
    exact ite_eq_right (ne_of_gt hx)
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  unfold row
  simp only [Pi.pow_apply,Nat.cast_ofNat, Nat.reduceSub,pow_one]
  field_simp
  ring

lemma primitive_zero {a : ℝ} (ha : 0 < a) : ContinuousWithinAt (primitive a) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have h := ((hasDerivAt_neg (0:ℝ)).exp.const_sub 1).tendsto_slope_zero
  simp only [zero_add,neg_zero,Real.exp_zero,sub_self,sub_zero,one_mul,neg_neg,smul_eq_mul] at h
  have h2 := (h.mono_left (nhdsGT_le_nhdsNE _)).log one_ne_zero
  have hc : ContinuousAt (fun t : ℝ => log (t^2+a^2)/2) 0 := by fun_prop (disch:=positivity)
  have hh := h2.neg.sub hc.continuousWithinAt.tendsto
  simp only [log_one,neg_zero,zero_pow (by decide : 2 ≠ 0),zero_add,Real.log_pow,
    Nat.cast_ofNat,zero_sub,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  change Tendsto _ _ (𝓝 (primitive a 0))
  rw [primitive,ite_eq_left rfl]
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have hn := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp))).ne'
  rw [primitive,ite_eq_right hp.ne',Real.log_mul (inv_ne_zero hp.ne') hn,Real.log_inv]
  ring

lemma primitive_top (a : ℝ) : Tendsto (primitive a) atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 := (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds.div_atTop (a:=a) tendsto_id).pow 2)
  have h := (h1.log (by norm_num)).neg.sub ((h2.log (by norm_num)).div_const 2)
  simp only [sub_zero,Real.log_one,zero_pow (by decide : 2 ≠ 0),add_zero,zero_div,neg_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have he : t^2+a^2 = t^2*(1+(a/t)^2) := by field_simp
  simp only [id_eq,primitive,ite_eq_right ht.ne']
  rw [he,Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
  ring

theorem row_value {a : ℝ} (ha : 0 < a) (hc : cos a = 1) (hs : sin a = 0) :
    IntegrableOn (row a) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), row a t) = log a := by
  have h1 := integrableOn_Ioi_deriv_of_nonneg (primitive_zero ha) (primitive_deriv a)
    (row_pos ha hc hs) (primitive_top a)
  refine ⟨h1,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (primitive_zero ha) (primitive_deriv a)
    h1 (primitive_top a),primitive,ite_eq_left rfl,zero_sub,neg_neg]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.row_value
