import ArchDom
import ArchSeries

namespace Erdos137.Trace
open MeasureTheory Real Set Filter Topology
noncomputable section

lemma part_value {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (∫ t, part a b k t) = ((min a b * evenCost k (min a b/a):ℝ):ℂ) := by
  have hz : 0 < 2*((k:ℝ)+1) := by positivity
  simp_rw [part_eq]
  rw [integral_sub ((pair_int ha hb le_rfl).div_const _) (resolvent_int ha hb hz),
    integral_div,pair_base ha hb,resolvent_value ha hb hz]
  rw [← Complex.ofReal_div,← Complex.ofReal_sub]
  congr 1
  unfold evenCost
  rw [show 2*((k:ℝ)+1) = (↑(2*(k+1):ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  push_cast
  field_simp
  ring

def psiTotal (a b t : ℝ) := ∑' k, part a b k t

lemma psiTotal_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Integrable (psiTotal a b) := by
  refine (part_norm_int ha hb).mono' ?_ ?_
  · exact AEStronglyMeasurable.tsum (fun k => (part_int ha hb k).aestronglyMeasurable)
  exact Eventually.of_forall fun t => norm_tsum_le_tsum_norm (part_sum a b t).norm

lemma psiTotal_value {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t, psiTotal a b t) = ((min a b * costSum (min a b / a):ℝ):ℂ) := by
  have h1 : HasSum (fun k => ∫ t, part a b k t) (∫ t, psiTotal a b t) :=
    hasSum_integral_of_dominated_convergence (F:=part a b) (fun k t => ‖part a b k t‖)
      (fun k => (part_int ha hb k).aestronglyMeasurable) (fun _ => Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun t => (part_sum a b t).norm) (part_norm_int ha hb)
      (Eventually.of_forall fun t => (part_sum a b t).hasSum)
  have h2 := (even_series (div_pos (lt_min ha hb) ha)
    ((div_le_one ha).mpr (min_le_left a b))).mul_left (min a b)
  simp_rw [part_value ha hb] at h1
  exact h1.unique (Complex.hasSum_ofReal.mpr h2)

end
end Erdos137.Trace
#print axioms Erdos137.Trace.psiTotal_value
