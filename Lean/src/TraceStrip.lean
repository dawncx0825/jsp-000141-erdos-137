import TraceContinue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Erdos137.Trace
open Filter Topology MeasureTheory Set Complex
noncomputable section

def loss (u : ℝ) := (centered u : ℂ)
def initial (u : ℝ) := if u ∈ Ioc (0:ℝ) 1 then ((Real.log 9):ℂ)*u else 0

lemma initialMellin {s : ℂ} (hs : s.re < 1) :
    HasMellin initial (-s) (-((Real.log 9:ℝ):ℂ)/(s-1)) := by
  have hlt : -1 < (-s).re := by rwa [neg_re,neg_lt_neg_iff]
  have h : (fun u : ℝ => (u:ℂ)^(-s-1) • initial u) =
      (Ioc 0 1).indicator (fun u : ℝ => ((Real.log 9:ℝ):ℂ)*(u:ℂ)^(-s)) := by
    funext u
    by_cases hu : u ∈ Ioc (0:ℝ) 1
    · have h0 : (u:ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
      rw [initial,ite_eq_left hu,indicator_of_mem hu,smul_eq_mul,cpow_sub _ _ h0,cpow_one]
      field_simp
    · rw [initial,ite_eq_right hu,indicator_of_notMem hu,smul_zero]
  unfold HasMellin MellinConvergent mellin
  rw [h]
  constructor
  · apply Integrable.integrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    have hi : IntervalIntegrable (fun u : ℝ => (u:ℂ)^(-s)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_cpow' hlt
    exact hi.1.const_mul _
  have h0 : -s+1 ≠ 0 := by
    intro he
    have := congrArg re he
    simp at this
    linarith
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
    integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,integral_cpow (Or.inl hlt),
    ofReal_one,ofReal_zero,one_cpow,zero_cpow h0,sub_zero,show -s+1 = -(s-1) by ring,div_neg]
  ring

lemma loss_eq : Set.EqOn loss (fun t => traceG t - initial t) (Ioi 0) := by
  intro u hu
  change loss u = traceG u - initial u
  have hu' : 0 < u := hu
  by_cases h : 1 < u
  · rw [traceG_eq h,initial,ite_eq_right (by exact fun k => not_le.mpr h k.2),sub_zero]
    rfl
  rw [initial,ite_eq_left (show u ∈ Ioc (0:ℝ) 1 from ⟨hu',le_of_not_gt h⟩)]
  unfold traceG cutLinear dilation rawLog loss centered
  rw [ite_eq_right h,show (1/9:ℝ)*u = u/9 by ring]
  push_cast
  ring

theorem loss_strip {s : ℂ} (hs : 0 < s.re) (hu : s.re < 1) :
    HasMellin loss (-s) (-factor s * deriv riemannZeta s) := by
  have hf := traceG_strip hs hu
  have hg := initialMellin hu
  have ha := hasMellin_sub hf.1 hg.1
  have hh : Set.EqOn (fun t : ℝ => (t:ℂ)^(-s-1) • loss t)
      (fun t : ℝ => (t:ℂ)^(-s-1) • (traceG t - initial t)) (Ioi 0) :=
    fun t ht => congrArg (fun x : ℂ => (t:ℂ)^(-s-1) • x) (loss_eq ht)
  refine ⟨(integrableOn_congr_fun hh measurableSet_Ioi).mpr ha.1,?_⟩
  exact (setIntegral_congr_fun measurableSet_Ioi hh).trans
    (ha.2.trans (by rw [hf.2,hg.2]; ring))

theorem full_pair (s : ℂ) (h : s.re = 1/2) :
    (mellin loss (-s) * mellin traceF (-(1-s)) +
      mellin traceF (-s) * mellin loss (-(1-s)))/2 =
      (kernel s + kernel (1-s))/2 * mellin traceF (-s) * mellin traceF (-(1-s)) := by
  have h' : (1-s).re = 1/2 := by rw [sub_re,one_re]; linarith
  have hs : 0 < s.re := by linarith
  have hu : s.re < 1 := by linarith
  have ht : 0 < (1-s).re := by linarith
  have hv : (1-s).re < 1 := by linarith
  rw [(loss_strip hs hu).2,(loss_strip ht hv).2,(traceF_strip hs hu).2,(traceF_strip ht hv).2]
  exact criticalProduct s factor h

end
end Erdos137.Trace
#print axioms Erdos137.Trace.loss_strip
#print axioms Erdos137.Trace.full_pair
