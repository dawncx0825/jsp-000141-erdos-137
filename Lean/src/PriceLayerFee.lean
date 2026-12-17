import PriceSummed
import PriceScaled

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset Real
open Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E]
  {α β : Type} [Fintype α] [Fintype β]
  (v : FinPlace E) (V : α → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → β → ℕ) (z : α → ℕ)
  (k : Branch E r → β → 𝓞 E)
  (fee : Branch E r → ℝ)

def clearCost := ∑ c, (∑ i, (d c i:ℝ) * price (slotMap v c.2 (k c i:E))) /
    (v.resPrime.val:ℝ)^c.1.val

theorem nativeCost :
    (∑ c, (∑ i, (marks v r X t (V i) c:ℝ) * price (slotMap v c.2 ((z i:𝓞 E):E))) /
      (v.resPrime.val:ℝ)^c.1.val) =
       ∑ i, (-log (v.abv (z i))) * markedRate v r X (V i) t := by
  simp only [sum_div,markedRate,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
  rw [price,slot_norm,show ((z i:𝓞 E):E) = z i by simp,map_natCast]
  ring

theorem fee_sum (D : Band) (U : ℝ) (τ : β → ℝ) :
    (∑ c, accountLayer v V r X t d (fun i => z i) k fee D U τ c) =
      (∑ c, rowFee (d c) τ D U) + D.width * (((∑ c, fee c/(v.resPrime.val:ℝ)^c.1.val) -
       ∑ i, (-log (v.abv (z i))) * markedRate v r X (V i) t) + clearCost v r d k) := by
  unfold accountLayer
  simp only [sum_add_distrib,← mul_sum,sub_div,add_div,sum_sub_distrib]
  rw [nativeCost]
  unfold clearCost
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.fee_sum
