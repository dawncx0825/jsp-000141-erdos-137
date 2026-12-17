import OAI.NumberTheory.Beal.Band
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal Finset Real MeasureTheory
open scoped Classical BigOperators
noncomputable section

/-- Reduce the covering bands to the logarithmic circle. A cover may
overlap or wrap across a period boundary. -/
theorem covered_period {I : Type} [Fintype I] {p : ℝ} (hp : 1 < p)
    (D : I → Band)
    (hc : ∀ r : ℝ, 0 < r → ∃ (i : I) (m : ℤ), p^m*r ∈ D i) :
    log p ≤ ∑ i, (D i).len := by
  let P := log p
  let _ : Fact (0 < P) := ⟨log_pos hp⟩
  let c (i : I) := (log (D i).lo + log (D i).hi)/2
  let B (i : I) := Metric.closedBall (c i : AddCircle P) ((D i).len/2)
  have hu : Set.univ ⊆ ⋃ i, B i := by
    intro x hx
    clear hx
    induction x using QuotientAddGroup.induction_on
    rename_i x
    obtain ⟨i,m,hm⟩ := hc (exp x) (exp_pos x)
    have lo := log_le_log (D i).pos hm.1
    have hi := log_le_log ((D i).mem_pos hm) hm.2.le
    have hp₀ : 0 < p := zero_lt_one.trans hp
    rw [log_mul (zpow_pos hp₀ _).ne' (exp_pos _).ne',log_zpow,log_exp] at lo hi
    refine Set.mem_iUnion.mpr ⟨i,Metric.mem_closedBall.mpr ?_⟩
    have he : (x : AddCircle P) = (↑((m:ℝ)*P + x) : AddCircle P) := by
      rw [← zsmul_eq_mul,AddCircle.coe_add,AddCircle.coe_zsmul,AddCircle.coe_period,
        smul_zero,zero_add]
    change dist (x : AddCircle P) (c i : AddCircle P) ≤ _
    rw [he,dist_eq_norm,← AddCircle.coe_sub]
    refine QuotientAddGroup.norm_mk_le_norm.trans ?_
    rw [Real.norm_eq_abs,(D i).len_eq]
    unfold P c
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  have hb := (measure_mono (μ:=volume) hu).trans (measure_iUnion_fintype_le volume B)
  rw [AddCircle.measure_univ] at hb
  refine (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun i _ => (D i).len_pos.le)).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (D i).len_pos.le)]
  refine hb.trans (sum_le_sum fun i _ => ?_)
  unfold B
  rw [AddCircle.volume_closedBall,show 2 * ((D i).len / 2) = (D i).len by ring]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms covered_period
