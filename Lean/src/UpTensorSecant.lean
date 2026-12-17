import UpTensorSweep
import Mathlib.Analysis.Convex.Slope
namespace Erdos137.Calibration
open Real Finset
open scoped Classical BigOperators
noncomputable section

theorem interior {a b h M : ℝ} {f : ℝ → ℝ}
    (hc : ConvexOn ℝ (Set.Icc a b) f) (hh : 0 < h)
    (hm : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    {x y : ℝ} (hx : a+h ≤ x) (hy : y ≤ b-h) (hxy : x < y) :
    |f y - f x| ≤ 2*M/h * (y-x) := by
  have ha : a < x := by linarith
  have hb : y < b := by linarith
  have hab : a ≤ b := by linarith
  have ix : x ∈ Set.Icc a b := ⟨ha.le,by linarith⟩
  have iy : y ∈ Set.Icc a b := ⟨by linarith,hb.le⟩
  have ia := Set.left_mem_Icc.mpr hab
  have ib := Set.right_mem_Icc.mpr hab
  have hM := (abs_nonneg _).trans (hm x ix)
  have le : -(2*M/h) ≤ (f x-f a)/(x-a) := by
    rw [← neg_div,div_le_div_iff₀ hh (sub_pos.mpr ha)]
    nlinarith [mul_le_mul_of_nonneg_right (show -(2*M) ≤ f x - f a by
      linarith [(abs_le.mp (hm x ix)).1,(abs_le.mp (hm a ia)).2]) hh.le]
  have ge : (f b-f y)/(b-y) ≤ 2*M/h := by
    rw [div_le_div_iff₀ (sub_pos.mpr hb) hh]
    nlinarith [mul_le_mul_of_nonneg_right (show f b - f y ≤ 2*M by
      linarith [(abs_le.mp (hm b ib)).2,(abs_le.mp (hm y iy)).1]) hh.le]
  have hlo := (le_div_iff₀ (sub_pos.mpr hxy)).mp (le.trans (hc.slope_mono_adjacent ia iy ha hxy))
  have hhi := (div_le_iff₀ (sub_pos.mpr hxy)).mp ((hc.slope_mono_adjacent ix ib hxy hb).trans ge)
  rw [neg_mul] at hlo
  exact abs_le.mpr ⟨hlo,hhi⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.interior
