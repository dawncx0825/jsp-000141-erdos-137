import ShiftFinite
import ShiftDensity

namespace Erdos137.Shift
open Real Set MeasureTheory
noncomputable section

lemma rowEnd_meas (a A X : ℝ) : Measurable (fun u => rowEnd a (A*u) (A*X)) := by
  unfold rowEnd archRow
  apply Measurable.div_const
  apply Measurable.add
  · apply Finset.measurable_sum
    intro i hi
    simp only [direct]
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) <;> fun_prop
  · apply Finset.measurable_sum
    intro i hi
    simp only [reflected]
    fun_prop

theorem Slot.density_meas (s : Slot) (A B X : ℝ) : Measurable (s.density A B X) := by
  have hs : Measurable (s.stop A B X) := by unfold stop; fun_prop
  have hc : Measurable (carryRow s.α A B X) :=
    ((rowEnd_meas _ _ _).sub (rowEnd_meas _ _ _)).sub (rowEnd_meas _ _ _)
  exact (((hc.add hs).add (s.finite_measurable _ _ _)).add
    (measurable_const.mul measurable_id)).add measurable_const

lemma rem_int (a X t : ℝ) : IntervalIntegrable (remainder t) volume a X := by
  have hm : Measurable (remainder t) := measurable_clipped.comp (measurable_const.div measurable_id)
  apply intervalIntegrable_iff.mpr
  apply (integrableOn_const (C:=(9:ℝ)) (by simp)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs]
    exact clipped_le _

end
end Erdos137.Shift
#print axioms Erdos137.Shift.Slot.density_meas
