import ShiftBernSlice

namespace Erdos137.Shift
open Real MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section

structure WeakNull (f : ℝ → ℝ → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  int : ∀ X, 0 ≤ X → ∀ a b, 0 < a → a ≤ b → IntervalIntegrable (f X) volume a b
  bound : ∀ X, 0 ≤ X → ∀ a b, 0 < a → a ≤ b → ‖∫ t in a..b, f X t‖ ≤ C
  limit : ∀ a b, 0 < a → a ≤ b → Tendsto (fun X => ∫ t in a..b, f X t) atTop (𝓝 0)

def above (f : ℝ → ℝ → ℝ) (a X : ℝ) :=
  if a ≤ X then ∫ t in a..X, f X t / t^2 else 0

variable {f : ℝ → ℝ → ℝ} {C a : ℝ} (h : WeakNull f C)

theorem WeakNull.above_bound (h : WeakNull f C) (ha : 0 < a) (X : ℝ) :
    ‖above f a X‖ ≤ C / a^2 := by
  unfold above
  split
  next haX =>
    have hx := ha.le.trans haX
    rw [strip_eq ha haX (h.int X hx _ _ ha haX)]
    apply (norm_setIntegral_le_of_norm_le_const_ae (C:=C) measure_Ioc_lt_top _).trans
    · rw [volume_real_Ioc_of_le (by positivity),sub_zero,mul_one_div]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact h.bound X hx _ _ ha (le_min haX ((strip_iff ha hz.1).mpr hz.2))
  next =>
    rw [norm_zero]
    exact div_nonneg h.nonneg (sq_nonneg _)

theorem strip_measurable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    AEStronglyMeasurable (strip a b g) (volume.restrict (Ioc 0 (1/a^2))) := by
  have hc : ContinuousOn (fun z => min b (√z)⁻¹) (Ioc 0 (1/a^2)) :=
    continuousOn_const.inf (continuous_sqrt.continuousOn.inv₀ (fun z hz =>
      (sqrt_pos_of_pos hz.1).ne'))
  have hm : MapsTo (fun z => min b (√z)⁻¹) (Ioc 0 (1/a^2)) [[a,b]] := by
    rw [uIcc_of_le hab]
    exact fun z hz => ⟨le_min hab ((strip_iff ha hz.1).mpr hz.2),min_le_left _ _⟩
  exact ((intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc).comp hc hm).aestronglyMeasurable
    measurableSet_Ioc

theorem WeakNull.above_limit (h : WeakNull f C) (ha : 0 < a) :
    Tendsto (above f a) atTop (𝓝 0) := by
  let S := Ioc (0:ℝ) (1/a^2)
  have he : above f a =ᶠ[atTop] fun X => ∫ z in S, strip a X (f X) z := by
    filter_upwards [eventually_ge_atTop a] with X hX
    rw [above,if_pos hX,strip_eq ha hX (h.int X (ha.le.trans hX) _ _ ha hX)]
  rw [tendsto_congr' he]
  have hz : (∫ _ in S, (0:ℝ)) = 0 := by simp
  rw [← hz]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrableOn_const measure_Ioc_lt_top.ne) ?_
  · filter_upwards [eventually_ge_atTop a] with X hX
    exact strip_measurable ha hX (h.int X (ha.le.trans hX) _ _ ha hX)
  · filter_upwards [eventually_ge_atTop a] with X hX
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet S from measurableSet_Ioc)]
      with z hZ
    exact h.bound X (ha.le.trans hX) _ _ ha (le_min hX ((strip_iff ha hZ.1).mpr hZ.2))
  · filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet S from measurableSet_Ioc)]
      with z hZ
    apply (h.limit a (√z)⁻¹ ha ((strip_iff ha hZ.1).mpr hZ.2)).congr'
    filter_upwards [eventually_ge_atTop (√z)⁻¹] with X hX
    rw [strip,min_eq_right hX]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.WeakNull.above_limit
