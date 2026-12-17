import UpIntegral
import ShiftPairEval

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Shift.Pair
open MeasureTheory Finset Set
open scoped Classical
noncomputable section

variable {X : ℕ} {t : ℝ}
def density (s : Cell X) := (Set.Ico (left s) (right s)).indicator (fun u : ℝ => (u^2)⁻¹)

theorem density_eval (h1 : 1 ≤ (X:ℝ)) (ht : (X:ℝ) ≤ t) (s : Cell X) :
    Eval 1 t (density s) (cellMass s) := by
  obtain ⟨hl,hle,hr⟩ := Band.bounds s
  have h := h1.trans ht
  have hp : ∀ u ∈ Set.uIcc (1:ℝ) t, 0 < u := by
    rw [Set.uIcc_of_le h]
    exact fun u hu => zero_lt_one.trans_le hu.1
  have hi : IntervalIntegrable (fun u : ℝ => (u^2)⁻¹) volume 1 t :=
    ContinuousOn.intervalIntegrable (fun u hu =>
      ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hp u hu).ne')).continuousWithinAt)
  refine ⟨intervalIntegrable_iff.mpr (hi.def'.indicator measurableSet_Ico),?_⟩
  have hs : Set.Ico (left s) (right s) ⊆ Set.Ico 1 t := Set.Ico_subset_Ico hl (hr.trans ht)
  rw [density,intervalIntegral.integral_of_le h,← integral_Ico_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ico,inter_eq_self_of_subset_right hs,
    integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hle]
  have hd (u : ℝ) (hu : u ∈ Set.uIcc (left s) (right s)) :
      HasDerivAt (fun x : ℝ => -x⁻¹) ((u^2)⁻¹) u := by
    rw [Set.uIcc_of_le hle] at hu
    have hh := (hasDerivAt_inv (zero_lt_one.trans_le (hl.trans hu.1)).ne').neg
    rw [neg_neg] at hh
    exact hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hi.mono_set (by rw [Set.uIcc_of_le hle,Set.uIcc_of_le h]; exact Set.Icc_subset_Icc hl (hr.trans ht)))]
  simp only [left,right,cellMass,cellWidth,one_div]
  split <;> rw [inv_inv] <;> ring

theorem weighted_cells (hx : 1 ≤ (X:ℝ)) (ht : (X:ℝ) ≤ t) (f : Cell X → ℝ) :
    Eval 1 t (fun u => ∑ s, f s * density s u) (∑ s, cellMass s*f s) := by
  simp_rw [mul_comm (cellMass _)]
  exact Eval.sum univ fun i _ => (density_eval hx ht i).mul (f i)

theorem eval_cell {u : ℝ} (hu : 1 ≤ u) (hx : u < X) (f : Cell X → ℝ) :
    (∑ s, f s * density s u) = f (currentCell hu hx)/u^2 := by
  have he (s : Cell X) : u ∈ Set.Ico (left s) (right s) ↔ inside s u :=
    (inside_range s (zero_lt_one.trans_le hu)).symm
  rw [sum_eq_single (currentCell hu hx),density,
    indicator_of_mem ((he _).mpr (inside_current hu hx)),div_eq_mul_inv]
  · intro i _ hi
    rw [density,indicator_of_notMem (mt (he i).mp (mt (inside_unique hu hx i) hi)),mul_zero]
  simp

theorem eval_beyond {u : ℝ} (hx : (X:ℝ) ≤ u) (f : Cell X → ℝ) :
    (∑ s, f s * density s u) = 0 := by
  refine sum_eq_zero fun s _ => ?_
  rw [density,indicator_of_notMem (fun h => (not_lt.mpr ((Band.bounds s).2.2.trans hx)) h.2),
    mul_zero]

end
end Erdos137.Up
#print axioms Erdos137.Up.weighted_cells
