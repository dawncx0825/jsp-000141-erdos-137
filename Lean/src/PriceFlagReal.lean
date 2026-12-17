import PriceFlagProfit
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

variable {v z f} {D : LocalPair F E v.resPrime} {S : Selected v D z f}
  {b : 𝓞 F} (hf : f.Fits b v (fun i => (z i:E)))
  [LinearOrder (FirstFiber F v)]

include hr hf in
theorem flag_realized {q : E} (hz : (z 0:E) ≠ 0) (hq : (z 1:E) = (z 0:E)*q)
    (hb : b^2 = 3) (S : Selected v D z f)
    (N X : ℕ) (hX : 9 ≤ (X:ℝ)) {t ε : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hε : 0 < ε) :
    let d := principalOrder hF v (r:=r) N X ht ht'
    let n := 2*N
    let a := S.rate n t (f.w/t) + ((n:ℝ)+1)*meanContact v X n t D.Q r +
      index n * Module.finrank F E * rowRate v q t - ε
    ∃ (ω : ℝ) (ξ : ℂ_[v.resPrime]), f.w/t < ω ∧ ω < f.w/t+ε ∧ ‖ξ‖ = Real.exp (-ω) ∧
      DeckCharge (realSlot v) (flagSym hF v D.Q z f ξ n) 0 d
        (a + principalFee d (markFee v D.Q (flagConj hF) z n) + (depthSum d:ℝ)*((n:ℝ)/2*ω)) := by
  intro d n a
  obtain ⟨ω,ξ,B,U,V,J,hω,hω',hξ,h⟩ := S.realized hb hF n (even_two_mul N) hr hX t ε ht hε
  have hw₀ := (div_nonneg f.w_nonneg ht.le).trans hω.le
  refine ⟨ω,ξ,hω,hω',hξ,(flag_selected hF hw₀ hξ hr hf hz hq N X hX ht ht' B U V J).weak ?_⟩
  apply add_le_add_left
  apply add_le_add_left
  rw [row_raw]
  dsimp only [a,n]
  dsimp only [n] at h
  linarith only [h]
end
end Erdos137.Price
#print axioms Erdos137.Price.flag_realized
