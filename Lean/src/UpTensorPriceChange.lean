import UpTensorChoose
import UpPolarTotals
namespace Erdos137.Calibration
open Finset
open scoped Classical BigOperators
noncomputable section
variable {X γ : Type} [Fintype X] [Fintype γ] [Nonempty γ] {n : ℕ} [NeZero n]
    (E : γ × Fin n ≃ X) (p p₀ d d₀ : X → ℝ)

theorem split_price : (n:ℝ) * price p d = 𝔼 g, ∑ i, d (E (g,i)) * p (E (g,i)) := by
  unfold price
  rw [← Fintype.expect_equiv E (fun x => d (E x) * p (E x)) (fun x => d x * p x)
    (fun x => rfl),← univ_product_univ,expect_product,mul_expect]
  refine expect_congr rfl fun g _ => ?_
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne n))]

theorem price_difference (h g J : Fin n → ℝ) (a z : γ → ℝ)
    (hd : ∀ j i, d₀ (E (j,i)) = z j)
    (he : ∀ j i, d (E (j,i)) = z j + h i)
    (hp : ∀ j i, p (E (j,i)) = a j + g i - J i)
    (ha : (𝔼 j, a j) = 0)
    (hs : ∀ j, (∑ i, p (E (j,i))) = ∑ i, p₀ (E (j,i))) :
    (n:ℝ) * (price p d - price p₀ d₀) = mainBill h g J := by
  rw [mul_sub,split_price E,split_price E,← expect_sub_distrib]
  have hrow (j) : (∑ i, d (E (j,i)) * p (E (j,i))) -
      (∑ i, d₀ (E (j,i)) * p₀ (E (j,i))) = ∑ i, h i * p (E (j,i)) := by
    simp only [hd,he,add_mul,sum_add_distrib,← mul_sum,hs]
    ring
  simp only [hrow]
  simp only [hp,expect_sum_comm,← mul_expect,expect_sub_distrib,expect_add_distrib,ha,
    expect_const univ_nonempty,zero_add,mainBill]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.price_difference
