import PriceSymmetricGain
import PriceDiagonal
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Finset Matrix Scalar Erdos364.Relative
open scoped Classical Matrix
noncomputable section

theorem price_turn_ratio {K : Type*} [NormedField K] (n : ℕ) {a c d u v w : K}
    {L x z δ : ℝ} (hu : u ≠ 0) (hw : w ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0)
    (h₁ : price a = price u + z + δ - L + x/2)
    (h₂ : price (a*d) = price (u*w) + z + x) :
    (∑ h ∈ range n, price (layer n h a c d).det) =
      (∑ h ∈ range n, price (layer n h u v w).det) - index n * L + index n * δ +
        ∑ i : Fin (n+1), (i.val:ℝ)*((i.val:ℝ)*z + n/2*x) := by
  rw [price_step n ha hd,price_step n hu hw,h₁,h₂,
    Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)*((i:ℝ)*z + n/2*x))]
  simp_rw [mul_add (↑_ : ℝ) (_*z) _,← mul_assoc (↑_ : ℝ) (↑_ : ℝ) z,← sq]
  rw [sum_add_distrib,← sum_mul,← sum_mul,Scalar.sum_first,Scalar.sum_second]
  unfold index
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.price_turn_ratio
