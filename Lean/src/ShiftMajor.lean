import ShiftTail

namespace Erdos137.Shift
open MeasureTheory Real Set Filter Topology
noncomputable section

def entropy (t : ℝ) := t * log t
def numerator (X u : ℝ) := entropy (X-u) - entropy (X+u) + 2 * entropy u
def prim (X u : ℝ) := numerator X u / (2 * X * u)

lemma entropy_cont : Continuous entropy := Real.continuous_mul_log

lemma numerator_cont (X : ℝ) : Continuous (numerator X) := by
  unfold numerator
  exact ((entropy_cont.comp (continuous_const.sub continuous_id')).sub
    (entropy_cont.comp (continuous_const.add continuous_id'))).add (continuous_const.mul entropy_cont)

lemma prim_cont {a X : ℝ} (ha : 0 < a) (hX : a ≤ X) : ContinuousOn (prim X) (Icc a X) := by
  have h := ha.trans_le hX
  exact (numerator_cont X).continuousOn.div (by fun_prop) (fun u hu => by
    have := ha.trans_le hu.1
    positivity)

lemma prim_deriv {u X : ℝ} (hu : 0 < u) (hx : u < X) :
    HasDerivAt (prim X) (major X u / u^2) u := by
  have hX := hu.trans hx
  have h1 := (Real.hasDerivAt_mul_log (sub_pos.mpr hx).ne').comp u ((hasDerivAt_id' u).const_sub X)
  have h2 := (Real.hasDerivAt_mul_log (add_pos hX hu).ne').comp u ((hasDerivAt_id' u).const_add X)
  have h3 := ((h1.sub h2).add ((Real.hasDerivAt_mul_log hu.ne').const_mul 2)).div
    ((hasDerivAt_id' u).const_mul (2*X)) (by positivity : 2*X*u ≠ 0)
  convert h3 using 1
  · rfl
  simp only [major,Pi.add_apply,Pi.sub_apply,Function.comp_apply]
  field_simp
  ring

lemma major_int {a X : ℝ} (ha : 0 < a) (hX : a ≤ X) :
    IntervalIntegrable (fun u => major X u / u^2) volume a X := by
  have h1 : IntervalIntegrable (fun t => log (X+t)) volume a X := by
    simpa using (show IntervalIntegrable log volume (X+a) (X+X) by simp).comp_add_left X
  have h2 : IntervalIntegrable (fun t => log (X-t)) volume a X := by
    simpa using (show IntervalIntegrable log volume (X-a) (X-X) by simp).comp_sub_left X
  simp_rw [div_eq_mul_inv (major X _) (_^2)]
  apply ((h1.sub h2).div_const 2).mul_continuousOn
  rw [uIcc_of_le hX]
  exact (continuousOn_id.pow 2).inv₀ (fun u hu => pow_ne_zero 2 (ha.trans_le hu.1).ne')

theorem major_value {a X : ℝ} (ha : 0 < a) (hX : a ≤ X) :
    (∫ t in a..X, major X t / t^2) = prim X X - prim X a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hX (prim_cont ha hX)
    (fun _ hu => prim_deriv (ha.trans hu.1) hu.2) (major_int ha hX)

end
end Erdos137.Shift
#print axioms Erdos137.Shift.major_value
