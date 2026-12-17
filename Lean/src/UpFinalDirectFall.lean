import UpFinalJointSub
import UpFinalJointParams
set_option autoImplicit false
namespace Erdos137.FinalPlan
open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlanBox Erdos137.FinalClose Erdos137.FinalStage
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical BigOperators Topology
noncomputable section
attribute [local instance] Erdos137.Relative.Joint.allProfiles
set_option maxHeartbeats 3000000
theorem fall_point {x b e k c n d : ℝ}
    (hx : 100 ≤ x) (hb : 1 ≤ b) (he : 0 ≤ e)
    (hm : x^400*b^2*e ≤ x^(-15:ℤ)) (hk : k ≤ c*x)
    (hc : 0 ≤ c) (hn : 0 ≤ n) (hd : 0 ≤ d) :
    n * (d * x^250) * k * (2*(x^42*b)*(10*e) + Real.sqrt (2*(x^42*b))) ≤
    n*d*c*(x^275*Real.sqrt b) := by
  have h : 1 ≤ x := by linarith
  have h1 : 20*x^42 ≤ x^400 := by
    linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^42),
      pow_le_pow_right₀ h (by decide : 43 ≤ 400), show 0 ≤ x^42 by positivity]
  have h2 := (mul_le_mul_of_nonneg_right (mul_le_mul h1 (le_self_pow₀ hb (by decide : (2:ℕ) ≠ 0))
    (by positivity) (by positivity)) he).trans (hm.trans (zpow_le_one_of_nonpos₀ h (by decide)))
  have h3 : Real.sqrt (2*(x^42*b)) ≤ 2*x^21*Real.sqrt b := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ x^42*b by positivity]
  have h4 : 2*(x^42*b)*(10*e)+Real.sqrt (2*(x^42*b)) ≤ 3*x^21*Real.sqrt b := by
    linarith only [h2,h3,one_le_mul_of_one_le_of_one_le (one_le_pow₀ h (n:=21)) (Real.one_le_sqrt.mpr hb)]
  have h5 : 3*x^272 ≤ x^275 := by
    linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^272),
      pow_le_pow_right₀ h (by decide : 273 ≤ 275), show 0 ≤ x^272 by positivity]
  have ha := mul_le_mul (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ n*(d*x^250)))
    h4 (by positivity) (by positivity)
  linarith only [ha,mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ n*d*c*Real.sqrt b)]

theorem fall_sum {x b n c j v : ℝ} (hx : 1 ≤ x) (hb : x^600 ≤ b)
    (hj : 0 ≤ j) (h : v ≤ n*(j*(c*(x^275*Real.sqrt b)))) (hn : n*c*100 ≤ x^10) :
    4*v ≤ x^(-10:ℤ)/4*(b*j) := by
  have hx0 : 0 < x := by linarith
  have hb0 : 0 ≤ b := (by positivity : 0 ≤ x^600).trans hb
  have hs : x^295 ≤ Real.sqrt b := by
    refine (pow_le_pow_right₀ hx (by decide : 295 ≤ 300)).trans ?_
    rw [Real.le_sqrt (by positivity) hb0, ← pow_mul]; exact hb
  have ha := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ j*x^275*Real.sqrt b*x^10)
  have hc := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ Real.sqrt b*j)
  have hd := congrArg (fun a => a*j) (Real.mul_self_sqrt hb0)
  rw [show x^(-10:ℤ)=1/x^10 by simp [one_div]]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x^10),ha,hc,hd,mul_nonneg hb0 hj]

theorem fall_depth {x b e k d j a : ℝ} (hx : 1 ≤ x) (hb : 1 ≤ b)
    (hj : 0 ≤ j) (he : 0 ≤ e) (hd : 0 ≤ d) (hdx : 3*d ≤ x)
    (hk : 0 ≤ k) (hkp : k*x^250 ≤ x^300)
    (ha : a ≤ x^41) (hm : x^400*b^2*e ≤ x^(-15:ℤ)) :
    3*(j*(k*e*(x^300*b/2))*(d*(b*a))) ≤ x^(-15:ℤ)*(b*j) := by
  have h : 3*d*k*x^341 ≤ x^400 := by
    have t := mul_le_mul hdx hkp (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ x^91),
      pow_le_pow_right₀ hx (by decide : 392 ≤ 400)]
  have hi := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 3*j*k*e*x^300*b*d*b)
  have hh := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ e*b*b*j)
  have hz := mul_le_mul_of_nonneg_right hm hj
  have hb' := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x^(-15:ℤ)*j)
  linarith only [hi,hh,hz,hb',show 0 ≤ x^(-15:ℤ)*j by positivity]
end
end Erdos137.FinalPlan
