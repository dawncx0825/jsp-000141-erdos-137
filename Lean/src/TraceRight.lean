import TraceMellin

namespace Erdos137.Trace
open Real Filter Topology Asymptotics MeasureTheory Set
noncomputable section

def factor (s : ℂ) := (1-9*((1/9:ℝ):ℂ)^s)/s

private lemma raw_eq (f : ℝ → ℂ) (hf : ∀ {u}, u < 1 → f u = 0) (s : ℂ) :
    mellin f (-s) = ∫ t in Ioi (1:ℝ), f t * (t:ℂ)^(-(s+1)) := by
  simp only [mellin,smul_eq_mul,show -s-1 = -(s+1) by ring]
  rw [← integral_Ici_eq_integral_Ioi (x:=(1:ℝ))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ici (1:ℝ)) (fun t ht => by
    rw [hf (show t < 1 from lt_of_not_ge ht),zero_mul])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
    rw [hf (show t < 1 from lt_of_le_of_lt (le_of_not_gt ht) zero_lt_one),mul_zero])]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

private lemma high (f : ℝ → ℂ) (hf : LocallyIntegrableOn f (Ioi 0))
    (hz : ∀ {u}, u < 1 → f u = 0)
    (hg : ∀ u : ℝ, 1 ≤ u → ‖f u‖ ≤ u^2)
    {s : ℂ} (hs : 2 < s.re) : MellinConvergent f (-s) := by
  refine mellinConvergent_of_isBigO_rpow (a:=-2) (b:=-s.re-1) hf ?_
    (by rw [Complex.neg_re]; linarith) (smallOrigin hz _) (by rw [Complex.neg_re]; linarith)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [neg_neg,rpow_two,one_mul]
  exact (hg t ht).trans (le_norm_self _)

private lemma rawFloorSmall {u : ℝ} (h : u < 1) : rawFloor u = 0 := by
  simp [rawFloor,Nat.floor_eq_zero.mpr h]

private lemma rawLogSmall {u : ℝ} (h : u < 1) : rawLog u = 0 := by
  simp [rawLog,Nat.floor_eq_zero.mpr h]

private lemma rawLogBound (u : ℝ) (hu : 1 ≤ u) : ‖rawLog u‖ ≤ u^2 := by
  have hn : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using hu)
  have hp : 0 < (⌊u⌋₊:ℝ) := by exact_mod_cast hn
  have hl := (discreteError _ hn).2
  rw [rawLog,Complex.norm_real,norm_of_nonneg (log_natCast_nonneg _)]
  have ht := log_le_sub_one_of_pos hp
  have hv := mul_le_mul_of_nonneg_left ht hp.le
  have h1 : (1:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast hn
  have h2 := pow_le_pow_left₀ hp.le (Nat.floor_le (show 0 ≤ u by linarith)) 2
  linarith

private lemma scale {f : ℝ → ℂ} {s : ℂ} (hc : MellinConvergent f (-s))
    (hs : 2 < s.re) {v : ℂ} (hv : v = s * mellin f (-s)) :
    HasMellin (dilation f) (-s) (factor s * v) := by
  have h9 : (0:ℝ) < 1/9 := by norm_num
  have hd := hasMellin_sub hc (((MellinConvergent.comp_mul_left h9).mpr hc).const_smul (9:ℂ))
  refine ⟨hd.1,hd.2.trans ?_⟩
  rw [mellin_const_smul,mellin_comp_mul_left _ _ h9,neg_neg,hv,factor,smul_eq_mul,smul_eq_mul]
  have hn : s ≠ 0 := fun h => by norm_num [h] at hs
  field_simp

theorem traceF_right {s : ℂ} (hs : 2 < s.re) :
    HasMellin traceF (-s) (factor s * riemannZeta s) := by
  apply scale (high rawFloor rawFloorLocal rawFloorSmall _ hs) hs
  · rw [raw_eq _ rawFloorSmall,floorAbel (by linarith : 1 < s.re)]
  · intro t ht
    rw [rawFloor,Complex.norm_natCast]
    exact (Nat.floor_le (by linarith : 0 ≤ t)).trans (by nlinarith)

theorem dilation_right {s : ℂ} (hs : 2 < s.re) :
    HasMellin (dilation rawLog) (-s) (factor s * (-deriv riemannZeta s)) := by
  apply scale (high rawLog rawLogLocal rawLogSmall rawLogBound hs) hs
  rw [raw_eq _ rawLogSmall,logAbel hs]

theorem cut_right {s : ℂ} (hs : 1 < s.re) :
    HasMellin cutLinear (-s) ((log 9:ℝ)/(s-1)) := by
  have hlt : (-s).re < -1 := by rwa [Complex.neg_re,neg_lt_neg_iff]
  have h : (fun u : ℝ => (u:ℂ)^(-s-1) • cutLinear u) =
      (Ioi 1).indicator (fun u : ℝ => ((log 9:ℝ):ℂ)*(u:ℂ)^(-s)) := by
    funext u
    by_cases hu : 1 < u
    · have h0 : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [cutLinear,ite_eq_left hu,indicator_of_mem (show u ∈ Ioi (1:ℝ) from hu),smul_eq_mul,
        Complex.cpow_sub _ _ h0,Complex.cpow_one]
      field_simp
    · rw [cutLinear,ite_eq_right hu,indicator_of_notMem (show u ∉ Ioi (1:ℝ) from hu),smul_zero]
  unfold HasMellin MellinConvergent mellin
  rw [h]
  constructor
  · apply Integrable.integrableOn
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_Ioi_cpow_of_lt hlt zero_lt_one).const_mul _
  rw [setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right zero_le_one,
    integral_const_mul,integral_Ioi_cpow_of_lt hlt zero_lt_one,Complex.ofReal_one,Complex.one_cpow]
  rw [show -s+1 = -(s-1) by ring, neg_div_neg_eq]
  ring

theorem traceG_right {s : ℂ} (hs : 2 < s.re) :
    HasMellin traceG (-s) (factor s * (-deriv riemannZeta s) - (log 9:ℝ)/(s-1)) := by
  have h := dilation_right hs
  have k := cut_right (show 1 < s.re by linarith)
  rw [← h.2,← k.2]
  exact hasMellin_sub h.1 k.1

end
end Erdos137.Trace
#print axioms Erdos137.Trace.traceF_right
#print axioms Erdos137.Trace.traceG_right
