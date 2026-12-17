import ShiftBernJump
import ShiftWeak

namespace Erdos137.Shift
open Real MeasureTheory Filter
open scoped ArithmeticFunction Topology Interval
noncomputable section

def sawBound (A : ℝ) := ∑' n : ℕ, Λ n/(n:ℝ)^2 * (1/(4*A))

theorem sawCut_bound {A a b X : ℝ} (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b)
    (hX : 0 ≤ X) (B : ℝ) :
    ‖∫ t in a..b, sawCut A B X t‖ ≤ sawBound A := by
  rw [sawCut_integral hA ha hab hX B]
  have hs := summable_mangoldt_sq.mul_right (1/(4*A))
  have hh (n : ℕ) := sawTerm_abs hA B a (max a (min b (X/n))) n
  have hi := Summable.of_norm_bounded hs hh
  exact (norm_tsum_le_tsum_norm hi.norm).trans (hi.norm.tsum_le_tsum hh hs)

theorem sawWeak {A : ℝ} (hA : 0 < A) (B : ℝ) :
    WeakNull (fun X t => sawCut A B X t - pulse (A*t+B)) (2*sawBound A) := by
  constructor
  · exact mul_nonneg (by norm_num) (tsum_nonneg fun n => by positivity)
  · intro X hX a b ha hab
    exact (sawCut_int hA ha hab hX B).sub (pulse_affine_int hA.ne' ..)
  · intro X hX a b ha hab
    have hp : ‖∫ t in a..b, pulse (A*t+B)‖ ≤ sawBound A :=
      le_of_tendsto (weak_fourier hA B ha hab).norm
        ((eventually_ge_atTop (0:ℝ)).mono fun _ h => sawCut_bound hA ha hab h B)
    rw [intervalIntegral.integral_sub (sawCut_int hA ha hab hX B)
      (pulse_affine_int hA.ne' B a b),two_mul]
    exact (norm_sub_le ..).trans (add_le_add (sawCut_bound hA ha hab hX B) hp)
  · intro a b ha hab
    have hh : Tendsto (fun X => ∫ t in a..b, sawCut A B X t)
        atTop (𝓝 (∫ t in a..b, pulse (A*t+B))) := weak_fourier hA B ha hab
    have hl := hh.sub_const (∫ t in a..b, pulse (A*t+B))
    rw [sub_self] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with X hX
    exact (intervalIntegral.integral_sub (sawCut_int hA ha hab hX B)
      (pulse_affine_int hA.ne' B a b)).symm

theorem JumpTest.saw_limit (J : JumpTest) {A a : ℝ} (hA : 0 < A) (B : ℝ) (ha : 0 < a) :
    Tendsto (fun X => ∫ t in a..X,
      J.eval t * (sawCut A B X t - pulse (A*t+B)) / t^2) atTop (𝓝 0) :=
  J.weighted_limit (sawWeak hA B) ha

end
end Erdos137.Shift
#print axioms Erdos137.Shift.JumpTest.saw_limit
