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

theorem scale_powers {G g H : ℝ} (h : 2 ≤ g) (he : G = g^8)
    (hp : 0 ≤ H) (hh : 2*H ≤ g) :
    H ≤ G^5/2 ∧ G*H ≤ G^42 ∧ 2*H*(g^2)^3 ≤ G^42 ∧
    2*H*(g^2)^3 ≤ G^5/2 ∧ G^5 + G^5/2 + G*H + 2*H*(g^2)^3 ≤ G^250 := by
  have h1 : 1 ≤ g := by linarith
  have h2 : g ≤ G := he.symm ▸ le_self_pow₀ h1 (by decide : 8 ≠ 0)
  have h4 : 4 ≤ G := by
    rw [he]; exact (by norm_num : (4:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ (by norm_num) h 8)
  have hG : 1 ≤ G := by linarith
  have hn : 0 ≤ G := by linarith
  have h3 : 2*H*(g^2)^3 ≤ G := by
    refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (g^2)^3)).trans ?_
    rw [he,← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  have h5 : 2*G ≤ G^5 := by
    have hx : 2 ≤ G^4 := (by linarith : (2:ℝ) ≤ G).trans (le_self_pow₀ hG (by decide))
    exact (mul_le_mul_of_nonneg_right hx hn).trans_eq (pow_succ _ 4).symm
  have h6 : G*H ≤ G^5 := by
    have hH : H ≤ G := by linarith
    exact (mul_le_mul_of_nonneg_left hH hn).trans
      ((sq G).symm.trans_le (pow_le_pow_right₀ hG (by decide)))
  have h7 : 4 * G^5 ≤ G^250 := by
    refine (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ G^5)).trans ?_
    rw [← pow_succ'];exact pow_le_pow_right₀ hG (by decide)
  exact ⟨by linarith, h6.trans (pow_le_pow_right₀ hG (by decide)),
    h3.trans (le_self_pow₀ hG (by decide)),by linarith,by linarith⟩

theorem scale_error {G g : ℝ} (h : 2 ≤ g) (he : G = g^8)
    {δ : ℝ} (hd : δ ≤ 1) :
    δ + 2 * (δ + G * G ^ (-10 : ℤ)) ≤ g^7 := by
  have h1 : 1 ≤ g := by linarith
  have hG : 1 ≤ G := by rw [he];exact one_le_pow₀ h1
  have h2 : G * G ^ (-10 : ℤ) ≤ 1 := by
    norm_num [zpow_neg]
    rw [mul_inv_le_iff₀ (by positivity),one_mul]
    exact le_self_pow₀ hG (by decide)
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 7
  norm_num at h3
  linarith

theorem scale_secant {G g H ξ r : ℝ} (h : 2 ≤ g) (he : G = g^8) (hξ : 0 < ξ)
    (hu : 4*(H/(ξ/2))*r*(4*H+6) ≤ g) :
    H/(G^5/2)*(2*r*((4*H+6)*g^7)) ≤ ξ/2 := by
  have hg : 1 ≤ g := by linarith
  have hG : 1 ≤ G := by rw [he];exact one_le_pow₀ hg
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ ξ/2)) (by positivity : 0 ≤ g^7)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = (4*(H/(ξ/2))*r*(4*H+6))*(ξ/2)*g^7/2 := by field_simp;ring
    _ ≤ g*(ξ/2)*g^7/2 := by exact div_le_div_of_nonneg_right hc (by norm_num)
    _ = (ξ/2)*(G/2) := by rw [he];ring
    _ ≤ _ := by gcongr;exact le_self_pow₀ hG (by decide)

theorem scale_price {G g H ξ r F : ℝ} (h : 2 ≤ g) (he : G = g^8)
    (hh : 0 ≤ H) (hr : 0 ≤ r) (hξ : 0 < ξ)
    (hov : F ≤ g) (hu : H/2*r*(1/ξ) ≤ g^15) :
    (G^2)⁻¹*(H/2)*r*F ≤ ξ := by
  have hg : 0 < g := by linarith
  have hG : 0 < G := by rw [he];positivity
  rw [mul_assoc,mul_assoc,inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ H/2*(r*g) := by gcongr
    _ = (H/2*r*(1/ξ))*ξ*g := by field_simp
    _ ≤ g^15*ξ*g := by gcongr
    _ = _ := by rw [he];ring

theorem scale_end {G ξ r : ℝ} (h : 1 ≤ G) (hξ : 0 < ξ) (hr : 4*r/ξ ≤ G) :
    r * G ^ (-10 : ℤ) ≤ ξ / 4 := by
  have ht := (div_le_iff₀ hξ).mp hr
  have hu := mul_le_mul_of_nonneg_right (le_self_pow₀ h (by decide : 10 ≠ 0)) hξ.le
  rw [show G ^ (-10 : ℤ) = (G^10)⁻¹ by norm_num [zpow_neg],mul_inv_le_iff₀ (by positivity)]
  linarith

end
end Erdos137.FinalPlan
open Erdos137.FinalPlan
#print axioms scale_powers
#print axioms scale_secant
#print axioms scale_price
#print axioms scale_end
