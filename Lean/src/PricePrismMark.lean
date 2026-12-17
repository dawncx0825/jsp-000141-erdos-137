import PriceFullSheet
import PriceAuxDeck
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone NumberField ProbeCalculus.BProbe Finset Matrix
open Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : FinPlace E) (P : Prism v.resPrime E) {r : ℕ}
  (g : Branch E r → Gal(E/F)) (z : Fin 2 → 𝓞 E) (n : ℕ)

def prismMark (l : Branch E r) :=
  P.of.mapMatrix (rho (R:=𝓞 E) n (integralMark (g l) z))

def markFee (l : Branch E r) (i : Fin (n+1)) :=
  P.w (realSlot v l) (P.of (twist (g l) (z 0)^i.val))

omit [NumberField F] in
theorem prismMark_det (l : Branch E r) :
    (prismMark v P g z n l).det = P.of (twist (g l) (z 0)) ^ (n*(n+1)/2) := by
  rw [prismMark,← RingHom.map_det,rho_det,det_fin_two]
  simp [integralMark]

omit [NumberField F] in
theorem prismMark_live (hz : (z 0:E) ≠ 0) (l : Branch E r) :
    P.ev (realSlot v l) (prismMark v P g z n l).det ≠ 0 := by
  rw [prismMark_det,map_pow,P.ev_of]
  exact pow_ne_zero _ ((map_ne_zero _).mpr ((map_ne_zero (g l).symm).mpr hz))

omit [NumberField F] in
theorem prismMark_price (l : Branch E r) :
    (∑ i, markFee v P g z n l i) = P.w (realSlot v l) (prismMark v P g z n l).det := by
  have he : (∑ i : Fin (n+1), i.val) = n*(n+1)/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id,Nat.add_sub_cancel,Nat.mul_comm]
  simp only [prismMark_det,markFee,map_pow,P.w_pow,← sum_mul,← Nat.cast_sum,he]

variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
  (U : Whole m k → Actual E) (X t : ℝ)
  (d : Branch E r → Fin (n+1) → ℕ)

omit [NumberField F] in
theorem clear_split :
    clearCost v r (plan v U r X t d) (fun l => rowDen (g l) z) =
      ∑ l, ∑ i, (d l i:ℝ) * markFee v P g z n l i := by
  rw [clearCost]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [plan,rowDen,Sum.elim_inl,Sum.elim_inr,show ((1:𝓞 E):E) = 1 by rfl,map_one,
    show price (1:ℂ_[v.resPrime]) = 0 by simp [Scalar.price],mul_zero,sum_const_zero,add_zero,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [markFee,Prism.w,P.ev_of,← mul_div_assoc]
  rfl

end
end Erdos137.Price
#print axioms Erdos137.Price.clear_split
