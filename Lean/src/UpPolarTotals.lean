import UpPolarPick
import UpPolarInput
namespace Erdos137.Calibration
open Finset Real
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {σ : Type} [Fintype σ] [Nonempty σ]

def mainBill (h g J : Fin n → ℝ) := ∑ i, h i * (g i - J i)
def rearBill (H : ℝ) (h g Q : Fin n → ℝ) := ∑ i, (H-h i)*(g i + Q i)
def extraBill (H : ℝ) (h J Q : Fin n → ℝ) := ∑ i, (H-h i)*(J i + Q i)

theorem two_bills (H : ℝ) (h g J Q : Fin n → ℝ) :
    mainBill h g J + rearBill H h g Q =
      H * (∑ i, (g i-J i)) + extraBill H h J Q := by
  simp only [mainBill,rearBill,extraBill,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem averaged_extra (r : ℕ → ℝ) (J Q : σ → Fin n → ℝ) :
    (∑ s, ∑ i, bonus σ r 0 i * J s i) + (∑ s, ∑ i, bonus σ r 0 i * Q s i) =
      (𝔼 s, extraBill (r 0) (fun i : Fin n => r (i.val+1)) (J s) (Q s))/2 := by
  rw [expect_eq_sum_div_card,card_univ,← sum_add_distrib]
  unfold extraBill
  simp only [← sum_add_distrib,bonus,heightGain]
  simp only [sum_div]
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  ring

theorem polar_balance {F R S H u B C E D G J P ε : ℝ}
    (h₁ : H - (u*B - G + ε) ≤ F/2 + R/2 - D)
    (h₂ : C/2 + u*B - ε ≤ H+D-S)
    (h₃ : R - S ≤ J+ε)
    (h₄ : P+J = C+2*G)
    (h₅ : F-S ≤ E+ε) :
    P-E ≤ 6*ε := by
  linarith only [h₁,h₂,h₃,h₄,h₅]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.two_bills
#print axioms Erdos137.Calibration.averaged_extra
#print axioms Erdos137.Calibration.polar_balance
