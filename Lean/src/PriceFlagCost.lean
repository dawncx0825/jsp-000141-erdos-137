import PriceFlagRows
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Matrix Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  (v : FinPlace E) (P : Prism v.resPrime E) {χ : ℂ_[v.resPrime]} {w : ℝ}
  (hw : 0 ≤ w) (hχ : ‖χ‖ = Real.exp (-w)) {r : ℕ} (hr : 3 ≤ r)
  (z : Fin 2 → 𝓞 E) (f : Flag F)

def flagFee (w : ℝ) (n : ℕ) :=
  turnFee (realSlot v (D:=r)) (flagInput hF v P z) n w

def flagSym (χ : ℂ_[v.resPrime]) (n : ℕ) (l : Branch E r) :=
  rho n (flagRows hF v P z f χ l)

include hw hχ in
theorem flagSym_live (hz : (z 0:E) ≠ 0) (n : ℕ) (l : Branch E r) :
    P.ev (realSlot v l) (flagSym hF v P z f χ n l).det ≠ 0 := by
  rw [flagSym,rho_det,map_pow]
  exact pow_ne_zero _ (flagRows_live hF v P hw hχ z f hz l)

include hw hχ in
theorem flagFee_sum (hz : (z 0:E) ≠ 0) (n : ℕ) (l : Branch E r) :
    (∑ i, flagFee hF v P z w n l i) = P.w (realSlot v l) (flagSym hF v P z f χ n l).det := by
  have he : (∑ i : Fin (n+1), i.val) = n*(n+1)/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id,Nat.add_sub_cancel,Nat.mul_comm]
  have hcast : ((n*(n+1)/2:ℕ):ℝ) = (n:ℝ)*(n+1)/2 := by
    rw [← he,Nat.cast_sum,Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)),Scalar.sum_first]
  have hh : P.w (realSlot v l) (flagRows hF v P z f χ l).det =
      flagInput hF v P z l/(v.resPrime.val:ℝ)^l.1.val + w := by
    change price _ / (v.resPrime.val:ℝ)^l.1.val = _
    have hp : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.prop.pos
    rw [flagRows_price hF v P hw hχ z f hz,add_div,mul_div_cancel_right₀ _ (by positivity)]
  rw [flagSym,rho_det,P.w_pow,hh,hcast]
  simp only [flagFee,turnFee,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← sum_mul,← Nat.cast_sum,he,hcast,realSlot]
  ring

theorem flagFee_clear (n : ℕ) (d : Branch E r → Fin (n+1) → ℕ) (w : ℝ) :
    principalFee d (flagFee hF v P z w n) =
      principalFee d (markFee v P (flagConj hF) z n) + (depthSum d:ℝ)*((n:ℝ)/2*w) := by
  have he (l : Branch E r) (i) : flagFee hF v P z w n l i =
      markFee v P (flagConj hF) z n l i + (n:ℝ)/2*w := by
    rw [flagFee,turnFee,markFee,map_pow,P.w_pow];rfl
  simp only [principalFee,he,depthSum,mul_add,sum_add_distrib,Nat.cast_sum,sum_mul]

end
end Erdos137.Price
#print axioms Erdos137.Price.flagFee_sum
#print axioms Erdos137.Price.flagFee_clear
