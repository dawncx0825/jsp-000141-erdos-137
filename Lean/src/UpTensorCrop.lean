import UpTensorConcentrate
namespace Erdos137.Calibration
open Real Finset
open scoped Classical BigOperators
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

variable {μ b M R : ℝ}
def price (p d : A → ℝ) := 𝔼 x, d x * p x

def boundAt (μ b M R z : ℝ) :=
  2*b*R + (M*R+M*M)*outside b (z-μ)

theorem overshoot (hb : 0 ≤ b) (hm : b ≤ M) (hr : 0 ≤ R)
    {z p : ℝ} (hz : |z-μ| ≤ M) (hp : |p| ≤ M) :
    (max z (μ-b) - (μ-b))*(p+R) + (μ-b)*p - z*p ≤ boundAt μ b M R z ∧
    (μ+b - min z (μ+b))*(p+R) + z*p - (μ+b)*p ≤ boundAt μ b M R z := by
  have hm' := hb.trans hm
  have hd := abs_le.mp hz
  have he := abs_le.mp hp
  unfold boundAt outside
  split
  · have h₁ : (μ-z)*p ≤ M*M := (le_abs_self _).trans (by
      rw [abs_mul,abs_sub_comm]
      exact mul_le_mul hz hp (abs_nonneg _) hm')
    have h₂ : M*p ≥ -(M*M) := by nlinarith [mul_le_mul_of_nonneg_left he.1 hm']
    have h₃ : -(M*M) ≤ b*p := by
      have h : |b*p| ≤ M*M := by
        rw [abs_mul,abs_of_nonneg hb]
        exact mul_le_mul hm hp (abs_nonneg _) hm'
      exact (abs_le.mp h).1
    constructor
    · rcases max_choice z (μ-b) with h|h <;> rw [h]
      · nlinarith [mul_le_mul_of_nonneg_right hd.2 hr]
      have hx := mul_le_mul_of_nonneg_right (show p ≤ M from he.2) (sub_nonneg.mpr ((le_max_left ..).trans_eq h))
      nlinarith [mul_le_mul_of_nonneg_left hd.1 hm']
    · rcases min_choice z (μ+b) with h|h <;> rw [h]
      · nlinarith [mul_le_mul_of_nonneg_right hd.1 hr]
      have hx := mul_le_mul_of_nonneg_right (show p ≤ M from he.2) (sub_nonneg.mpr (h.symm.trans_le (min_le_left ..)))
      nlinarith [mul_le_mul_of_nonneg_left hd.2 hm']
  next h =>
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (lt_of_not_ge h)
    rw [max_eq_left (by linarith : μ-b ≤ z),min_eq_left (by linarith : z ≤ μ+b)]
    constructor <;> nlinarith

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.overshoot
