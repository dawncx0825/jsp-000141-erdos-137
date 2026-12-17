import ShiftBernStair

namespace Erdos137.Shift
open Real MeasureTheory Filter
open scoped Topology Interval
noncomputable section

variable {A B θ : ℝ} (hB : 0 < B) (hBA : B < A) (hθ : 0 ≤ θ) (h1 : θ < 1)

def JumpTest.carryTest (hB : 0 < B) (hBA : B < A) (hθ : 0 ≤ θ) (h1 : θ < 1) :=
  ((stairs (hB.trans hBA) hθ h1 1).plus (stairs hB hθ h1 (-1))).plus
    (stairs (sub_pos.mpr hBA) (le_refl 0) zero_lt_one (-1))

theorem JumpTest.carryTest_eval {t : ℝ} (ht : 0 ≤ t) :
    (carryTest hB hBA hθ h1).eval t = (carry θ A B t : ℝ) := by
  rw [carryTest,plus_eval,plus_eval,stairs_eval _ _ _ _ ht,
    stairs_eval _ _ _ _ ht,stairs_eval _ _ _ _ ht,carry,add_zero]
  push_cast
  ring

include hB hBA hθ h1 in
theorem carry_saw_limit {P a : ℝ} (hP : 0 < P) (Q : ℝ) (ha : 0 < a) :
    Tendsto (fun X => ∫ t in a..X,
      (carry θ A B t:ℝ) * (sawCut P Q X t - pulse (P*t+Q)) / t^2) atTop (𝓝 0) := by
  apply ((JumpTest.carryTest hB hBA hθ h1).saw_limit hP Q ha).congr'
  filter_upwards [eventually_ge_atTop a] with X hX
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hX] at ht
  dsimp only
  rw [JumpTest.carryTest_eval _ _ _ _ (ha.le.trans ht.1)]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.carry_saw_limit
