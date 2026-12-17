import ScalarCoreArch
import TraceProfile
import ArchFinite

/- Match the directed cell coefficients to the Mellin normalization of
the trace, including the split cells and the diagonal gamma term. -/
namespace Erdos137.Scalar.Core
open Erdos137.Relative Erdos137.Mixed Real Finset
noncomputable section
variable {X : ℕ}

theorem endpoint_eq (a b : ℝ) :
    Trace.endpoint a b = base (min a b)/2 + near a b/4 - opp a b/4 := by
  unfold Trace.endpoint Trace.logPart Trace.gammaZero base near opp logTerm
  rw [abs_sub_comm a b]
  ring

theorem minimum (s t : Cell X) : rect (fun a b => base (min a b)) s t =
    if s=t then base (hi s)-base (lo s) else 0 := by
  unfold rect diff
  dsimp only
  have hs := (endpoints s).2.1
  have ht := (endpoints t).2.1
  split
  · rename_i h; subst t
    rw [min_self,min_self,min_eq_left hs,min_eq_right hs]
    ring
  · rename_i hn
    rcases separate hn with h|h
    · rw [min_eq_left h,min_eq_left (h.trans ht),min_eq_left (hs.trans h),
        min_eq_left (hs.trans (h.trans ht))]
      ring
    · rw [min_eq_right h,min_eq_right (h.trans hs),min_eq_right (ht.trans h),
        min_eq_right (ht.trans (h.trans hs))]
      ring

theorem step_eq (s t : Cell X) :
    Trace.stepCost (lo s) (hi s) (lo t) (hi t) =
      (if s=t then diag s else 0) - gap s t - reflect s t := by
  have h : Trace.stepCost (lo s) (hi s) (lo t) (hi t) =
      rect (fun a b => base (min a b)) s t /2 + rect near s t/4 - rect opp s t/4 := by
    unfold Trace.stepCost rect diff
    simp_rw [endpoint_eq]
    ring
  rw [h,minimum]
  by_cases he : s=t
  · subst t; simp [gap,diag,reflect]
  · simp [he,gap,reflect]; ring

theorem form (f : Cell X → ℝ) :
    same f - reflection f =
      ∑ s, ∑ t, f s*f t*Trace.stepCost (lo s) (hi s) (lo t) (hi t) := by
  unfold same reflection
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  have he (t : Cell X) : f s*f t*Trace.stepCost (lo s) (hi s) (lo t) (hi t) =
      (if s=t then diag s*(f s)^2 else 0) - gap s t*(f s*f t) - reflect s t*(f s*f t) := by
    rw [step_eq]
    by_cases h : s=t
    · subst t; simp only [ite_true]; ring
    · simp only [h,ite_false]; ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ _)]

theorem trace_profile (hx : 1 ≤ X) : trace X = (Trace.profile X).A := by
  rw [trace,form,Trace.profile]
  dsimp only
  rw [Trace.cut_formula hx,Trace.archForm]
  have he (s : Cell X) :
      (∑ t : Cell X, cellT s * cellT t * Trace.stepCost (lo s) (hi s) (lo t) (hi t)) =
      ∑ j ∈ Ico 1 X, cellT s * Trace.weight j *
        Trace.stepCost (lo s) (hi s) (Trace.lower j) (Trace.upper j) := by
    rw [Fintype.sum_prod_type,← sum_attach (Ico 1 X)]
    apply sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    simp only [cellT,lo,hi,upper,lower,Trace.lower,Trace.upper,Trace.weight,
      ite_true,Bool.false_eq_true,ite_false,one_div,Trace.stepCost]
    ring
  simp_rw [he]
  rw [Fintype.sum_prod_type,← sum_attach (Ico 1 X)]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [cellT,lo,hi,upper,lower,Trace.lower,Trace.upper,Trace.weight,
    ite_true,Bool.false_eq_true,ite_false,one_div,Trace.stepCost]
  ring

end
end Erdos137.Scalar.Core
