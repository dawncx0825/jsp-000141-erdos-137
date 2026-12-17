import ScalarMeasurable

/- Both kernels in S (A-kernel), in the multiplicative frequency
variables. The factor 1/2 is the coefficient for one unordered pair. -/
namespace Erdos137.Scalar.Sink
open Real MeasureTheory Set Filter
noncomputable section

def kernel (same : Bool) (u v : ℝ) := if same then 1/|v-u| else 1/(v+u)
def load (same : Bool) (f : ℝ → ℝ) (u v : ℝ) := f v * kernel same u v / (2*v)

theorem measurable_load (same : Bool) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (load same f)) := by
  change Measurable (fun p : ℝ × ℝ => load same f p.1 p.2)
  cases same <;> simp only [load,kernel,ite_true,Bool.false_eq_true,ite_false]
    <;> fun_prop

theorem load_bound (same : Bool) {f : ℝ → ℝ} {u v C : ℝ}
    (hu : 0 ≤ u) (hv : 0 < v) (h : 2*u ≤ v) (h0 : 0 ≤ f v) (hf : f v ≤ C) :
    0 ≤ load same f u v ∧ load same f u v ≤ C*v^(-2:ℝ) := by
  obtain ⟨hl,ht⟩ := tail_kernel hu hv h
  have hk : 0 ≤ kernel same u v := by unfold kernel; split <;> positivity
  have hb : kernel same u v ≤ 2/v := by unfold kernel; split; exact ht; exact hl.trans ht
  refine ⟨by unfold load; positivity,?_⟩
  have he := mul_le_mul hf hb hk (h0.trans hf)
  refine (div_le_div_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2*v)).trans_eq ?_
  rw [Real.rpow_neg hv.le,Real.rpow_two]
  field_simp

theorem load_integral (same : Bool) {f : ℝ → ℝ} {u a b C : ℝ}
    (ha : 0 < a) (hab : a < b) (hu : 0 ≤ u) (hub : 2*u ≤ b) (_hc : 0 ≤ C)
    (hf : Measurable f) (hb : ∀ v, a < v → 0 ≤ f v ∧ f v ≤ if b ≤ v then C else 0) :
    IntegrableOn (load same f u) (Ioi a) ∧
      0 ≤ (∫ v in Ioi a, load same f u v) ∧
      (∫ v in Ioi a, load same f u v) ≤ C/b := by
  have hp := ha.trans hab
  let G := (Ioi b).indicator (fun v : ℝ => C*v^(-2:ℝ))
  have hi : Integrable G :=
    IntegrableOn.integrable_indicator
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hp).const_mul C) measurableSet_Ioi
  have hg : ∀ᵐ v ∂volume.restrict (Ioi a), 0 ≤ load same f u v ∧ load same f u v ≤ G v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (μ:=volume) (s:=Ioi a)
      (volume.ae_ne b)] with v hv hn
    obtain ⟨h0,hc'⟩ := hb v hv
    by_cases h : b < v
    · rw [ite_eq_left h.le] at hc'
      rw [show G v = C*v^(-2:ℝ) from indicator_of_mem (show v ∈ Ioi b from h) _]
      exact load_bound same hu (hp.trans h) (hub.trans h.le) h0 hc'
    · rw [ite_eq_right (show ¬ b ≤ v by exact fun h' => h (lt_of_le_of_ne h' (Ne.symm hn)))] at hc'
      simp [load,h0.antisymm hc' |>.symm,G,h]
  have hm : Measurable (load same f u) :=
    (measurable_load same hf).comp (measurable_const.prodMk measurable_id)
  have hf' : IntegrableOn (load same f u) (Ioi a) := by
    refine hi.integrableOn.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hg] with v hv
    rw [Real.norm_of_nonneg hv.1]
    exact hv.2
  refine ⟨hf',integral_nonneg_of_ae (hg.mono (fun _ h => h.1)),
    (integral_mono_ae hf' hi.integrableOn (hg.mono (fun _ h => h.2))).trans_eq ?_⟩
  rw [show (∫ v in Ioi a, G v) = ∫ v, G v by
    rw [← integral_indicator measurableSet_Ioi]
    unfold G
    rw [indicator_indicator,inter_eq_right.mpr (Ioi_subset_Ioi hab.le)]]
  unfold G
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hp,
    show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one]
  ring

end
end Erdos137.Scalar.Sink
