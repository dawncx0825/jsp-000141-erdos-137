import ShiftBernCut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Erdos137.Shift
open Real MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section

/-- Represent 1/t² by the length of (0,1/t²]. Each horizontal slice simply
shortens the upper endpoint. No continuity of the integrand is required. -/
def strip (a b : ℝ) (f : ℝ → ℝ) (z : ℝ) := ∫ t in a..min b (√z)⁻¹, f t

theorem strip_iff {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    x ≤ (√z)⁻¹ ↔ z ≤ 1/x^2 := by
  rw [le_inv_comm₀ hx (sqrt_pos_of_pos hz),sqrt_le_iff]
  simp [hx.le,inv_pow,one_div]

theorem strip_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t/t^2) = ∫ z in Ioc 0 (1/a^2), strip a b f z := by
  let μ := volume.restrict (Ioc a b)
  let ν := volume.restrict (Ioc (0:ℝ) (1/a^2))
  let : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let H (t z : ℝ) := if z ≤ 1/t^2 then f t else 0
  have hi : Integrable (Function.uncurry H) (μ.prod ν) := by
    have hm : MeasurableSet {p : ℝ × ℝ | p.2 ≤ 1/p.1^2} :=
      measurableSet_le measurable_snd (measurable_const.div (measurable_fst.pow_const 2))
    exact (hf.1.integrable.comp_fst ν).indicator hm
  rw [intervalIntegral.integral_of_le hab]
  trans ∫ t, ∫ z, H t z ∂ν ∂μ
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))] with t ht
    have hp := ha.trans ht.1
    have hd : 1/t^2 ≤ 1/a^2 := by gcongr; exact ht.1.le
    have he : Iic (1/t^2) ∩ Ioc 0 (1/a^2) = Ioc 0 (1/t^2) := by
      ext z
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hd⟩⟩
    change f t/t^2 = ∫ z in Ioc (0:ℝ) (1/a^2), (Iic (1/t^2)).indicator (fun _ => f t) z
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he,
      setIntegral_const,volume_real_Ioc_of_le (by positivity),sub_zero,smul_eq_mul]
    ring
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1/a^2))] with z hz
  have h := (strip_iff ha hz.1).mpr hz.2
  have he : Iic (√z)⁻¹ ∩ Ioc a b = Ioc a (min b (√z)⁻¹) := by
    ext t
    exact ⟨fun hh => ⟨hh.2.1,le_min hh.2.2 hh.1⟩,fun hh =>
      ⟨(le_min_iff.mp hh.2).2,hh.1,(le_min_iff.mp hh.2).1⟩⟩
  trans ∫ t in Ioc a b, (Iic (√z)⁻¹).indicator f t
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [H,indicator,mem_Iic,strip_iff (ha.trans ht.1) hz.1]
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he,
    strip,intervalIntegral.integral_of_le (le_min hab h)]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.strip_eq
