import ShiftConvex

namespace Erdos137.Shift
open Real Set Filter Topology
noncomputable section

def sameEnd (x y : ℝ) :=
  entropyK (min x y) + (entropyK |y-x| - entropyK x - entropyK y)/2 -
    Trace.gammaZero * min x y
  where entropyK := Trace.logPart

def oppEnd (x y : ℝ) :=
  (Trace.logPart x + Trace.logPart y - Trace.logPart (x+y))/2

theorem split_endpoint (x y : ℝ) :
    sameEnd x y + oppEnd x y = 2*Trace.endpoint x y := by
  unfold sameEnd sameEnd.entropyK oppEnd Trace.endpoint
  ring

lemma K_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt Trace.logPart (log t + 1) t := Real.hasDerivAt_mul_log ht.ne'

lemma same_lt {x y : ℝ} (hy : 0 < y) (h : y < x) :
    HasDerivAt (sameEnd x) ((log y - log (x-y))/2 - Trace.gammaZero) y := by
  have he : sameEnd x =ᶠ[𝓝 y] fun t =>
      Trace.logPart t + (Trace.logPart (x-t) - Trace.logPart x - Trace.logPart t)/2 -
        Trace.gammaZero*t := by
    filter_upwards [gt_mem_nhds h] with t ht
    simp only [sameEnd,sameEnd.entropyK,min_eq_right ht.le,
      abs_of_neg (sub_neg.mpr ht),neg_sub]
  have hh := (K_deriv (sub_pos.mpr h)).comp y ((hasDerivAt_id' y).const_sub x)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert ((K_deriv hy).add (((hh.sub_const (Trace.logPart x)).sub (K_deriv hy)).div_const 2)).sub
    ((hasDerivAt_id' y).const_mul Trace.gammaZero) using 1
  · rfl
  ring

lemma same_gt {x y : ℝ} (hy : 0 < y) (h : x < y) :
    HasDerivAt (sameEnd x) ((log (y-x) - log y)/2) y := by
  have he : sameEnd x =ᶠ[𝓝 y] fun t =>
      Trace.logPart x + (Trace.logPart (t-x) - Trace.logPart x - Trace.logPart t)/2 -
        Trace.gammaZero*x := by
    filter_upwards [lt_mem_nhds h] with t ht
    simp only [sameEnd,sameEnd.entropyK,min_eq_left ht.le,abs_of_pos (sub_pos.mpr ht)]
  have hh := (K_deriv (sub_pos.mpr h)).comp y ((hasDerivAt_id' y).sub_const x)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert ((((hh.sub_const (Trace.logPart x)).sub (K_deriv hy)).div_const 2).const_add
    (Trace.logPart x)).sub_const (Trace.gammaZero*x) using 1
  · rfl
  ring

lemma opp_deriv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (oppEnd x) ((log y - log (x+y))/2) y := by
  have hh := (K_deriv (add_pos hx hy)).comp y ((hasDerivAt_id' y).const_add x)
  convert (((K_deriv hy).const_add (Trace.logPart x)).sub hh).div_const 2 using 1
  · rfl
  ring

end
end Erdos137.Shift
#print axioms Erdos137.Shift.split_endpoint
#print axioms Erdos137.Shift.same_lt
#print axioms Erdos137.Shift.same_gt
#print axioms Erdos137.Shift.opp_deriv
