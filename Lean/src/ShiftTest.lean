import ShiftNoise

namespace Erdos137.Shift.JumpTest
open Real Set MeasureTheory Filter Topology
noncomputable section

variable (J : JumpTest) {a X K : ℝ}

lemma measurable : Measurable J.eval := by
  let f := fun (n : ℕ) (u : ℝ) => ∑ i ∈ J.trunc n,
    (Ici (J.pos i)).indicator (fun _ => J.coeff i) u
  refine measurable_of_tendsto_metrizable (f:=f) (fun n => ?_) ?_
  · exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ici
  apply tendsto_pi_nhds.mpr
  intro u
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u)] with n hn
  exact J.eval_eq hn

def weight (a : ℝ) := (Ioi a).indicator (fun u => J.eval u / u^2)

lemma weight_int (ha : 0 < a) (hj : ∀ u, 0 < u → |J.eval u| ≤ K) :
    Integrable (J.weight a) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
  have hm := J.measurable.div (measurable_id.pow_const 2)
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha).const_mul K
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hp : 0 < u := ha.trans hu
  change ‖J.eval u / u^2‖ ≤ K * u^(-2:ℝ)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp 2),Real.rpow_neg hp.le,
    Real.rpow_two,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hj _ hp) (sq_nonneg _)

theorem test_eq (ha : 0 < a) (hx : a ≤ X) :
    test (J.weight a) (log X) =
      ∫ u in a..X, J.eval u * remainder (log X) u / u^2 := by
  have hp := ha.trans_le hx
  rw [test,intervalIntegral.integral_of_le hx,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with u
  by_cases h : a < u
  · rw [weight,indicator_of_mem (show u ∈ Ioi a from h)]
    by_cases hh : u ≤ X
    · rw [indicator_of_mem (show u ∈ Ioc a X from ⟨h,hh⟩)]
      ring
    · rw [indicator_of_notMem (show u ∉ Ioc a X from fun he => hh he.2),remainder,
        Real.exp_log hp,clipped,ite_eq_right (mt (one_le_div (ha.trans h)).mp hh),mul_zero]
  · rw [weight,indicator_of_notMem (show u ∉ Ioi a from h),zero_mul,
      indicator_of_notMem (show u ∉ Ioc a X from fun he => h he.1)]

end
end Erdos137.Shift.JumpTest
#print axioms Erdos137.Shift.JumpTest.weight_int
#print axioms Erdos137.Shift.JumpTest.test_eq
