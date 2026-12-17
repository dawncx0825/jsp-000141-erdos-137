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
set_option maxHeartbeats 2000000
theorem quote_rate {x : ℝ} (hx : 100 ≤ x) :
    2*x*(100*x^(-20:ℤ)) ≤ x^(-10:ℤ)/4 ∧
    600*x^(-20:ℤ) ≤ x^(-10:ℤ)/4 := by
  have h : 1 ≤ x := by linarith
  have h0 : 0 < x := by linarith
  have ha : (2400:ℝ) ≤ x^9 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hx 9
    norm_num at this
    linarith
  have hb := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ x^(-20:ℤ) * x)
  have he : x^9 * (x^(-20:ℤ) * x) = x^(-10:ℤ) := by
    rw [show x^9 = x^(9:ℤ) by norm_cast, ← mul_assoc, ← zpow_add₀ h0.ne', ← zpow_add_one₀ h0.ne']
    norm_num
  have hc := le_mul_of_one_le_right (by positivity : 0 ≤ x^(-20:ℤ)) h
  have ht : 0 ≤ x^(-20:ℤ)*x := by positivity
  constructor <;> linarith

theorem quote_mult {x w a d p : ℝ} (hx : 100 ≤ x)
    (hp : p ≤ x) (hw : w ≤ x^42) (ha : a ≤ x) (hd : 0 ≤ d) (hd' : d ≤ x) :
    p + (2 + (w + a + Real.log 2/2))*d ≤ x^45 := by
  have h : 1 ≤ x := by linarith
  have h1 : x ≤ x^42 := le_self_pow₀ h (by decide)
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hc : 2 + (w + a + Real.log 2/2) ≤ 4*x^42 := by linarith
  have hu := mul_le_mul hc hd' hd (by positivity)
  have hm := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^43)
  linarith only [hu, hm, hp, h, le_self_pow₀ h (by decide : (43:ℕ) ≠ 0),
    pow_le_pow_right₀ h (by decide : 44 ≤ 45)]

theorem quote_tag {x n c : ℕ} (hx : 100 ≤ (x:ℝ)) (hn : n ≤ x)
    (hc : ((c:ℝ)+3)*3 ≤ (x:ℝ)) :
    (((x+1)*(n+1)*((c+n+1)*3):ℕ):ℝ) ≤ 4*(x:ℝ)^4 := by
  have hn' : (n:ℝ) ≤ (x:ℝ) := by exact_mod_cast hn
  push_cast
  have ht : ((c:ℝ)+n+1)*3 ≤ (x:ℝ)^2 := by nlinarith
  convert mul_le_mul (mul_le_mul (by linarith : (x:ℝ)+1 ≤ 2*x)
    (by linarith : (n:ℝ)+1 ≤ 2*x) (by positivity) (by positivity)) ht (by positivity) (by positivity) using 1 <;> ring

theorem quote_total {x n q e k L m : ℝ} (hx : 100 ≤ x) (hn : 0 ≤ n)
    (hn' : n ≤ 2*x) (hq : q ≤ 100*x^(-20:ℤ))
    (he : 0 ≤ e) (hk : 0 ≤ k) (hk' : (k+10)*(e*x^320) ≤ x^(-15:ℤ))
    (hg : x*x^(-15:ℤ) ≤ x^(-10:ℤ)/4)
    (hL : 0 ≤ L) (hL' : L ≤ 4*x^4) (hm : m ≤ x^45) :
    n*(q + e*L*m) + L*(3*e*x^300) ≤ x^(-10:ℤ) := by
  have h : 1 ≤ x := by linarith
  have hq' := (mul_le_mul_of_nonneg_left hq hn).trans
    ((mul_le_mul_of_nonneg_right hn' (by positivity)).trans (quote_rate hx).1)
  have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (mul_nonneg he hL)) hn
  have hb := mul_le_mul hn' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL' he)
    (by positivity : 0 ≤ x^45)) (by positivity) (by positivity)
  have hc := mul_le_mul_of_nonneg_right hL' (by positivity : 0 ≤ 3*e*x^300)
  have hd := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide : 50 ≤ 320)) he
  have hf := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide : 304 ≤ 320)) he
  have hi := mul_nonneg hk (by positivity : 0 ≤ e*x^320)
  have hj := le_mul_of_one_le_left (by positivity : 0 ≤ x^(-15:ℤ)) h
  linarith only [hq', ha, hb, hc, hd, hf, hi, hj, hk', hg, show 0 ≤ x^(-10:ℤ) by positivity]
end
end Erdos137.FinalPlan
