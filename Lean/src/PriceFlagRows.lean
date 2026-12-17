import PriceFlagWave
import PriceTurnFee
import PriceSelectedDeck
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

def flagConj (l : Branch E r) := ((baseEquiv hF).symm l.2).1

def flagInput (l : Branch E r) :=
  price (P.ev (realSlot v l) (P.of (twist (flagConj hF l) (z 0))))

def flagRows (χ : ℂ_[v.resPrime]) (l : Branch E r) :=
  flagMark (flagConj hF l) f z v P χ

theorem flagConj_true (m : Fin 4) (g : Gal(E/F)) :
    flagConj hF (embedCore v hr (m,trueFiber hF v g)) = g := by
  change ((baseEquiv hF).symm ((slotEquiv v).symm
    ((slotEquiv v) (baseEquiv hF (g,true))))).1 = g
  simp

include hw hχ in
theorem flagRows_live (hz : (z 0:E) ≠ 0) (l : Branch E r) :
    P.ev (realSlot v l) (flagRows hF v P z f χ l).det ≠ 0 := by
  rw [flagRows,flagMark_det,map_mul,P.ev_of]
  exact mul_ne_zero ((map_ne_zero _).mpr ((map_ne_zero (flagConj hF l).symm).mpr hz))
    (P.teich_ne (P.isTeich_teich ..) (teich_weight v P hw hχ (realSlot v l) |>.1) _)

include hw hχ in
theorem flagRows_price (hz : (z 0:E) ≠ 0) (l : Branch E r) :
    price (P.ev (realSlot v l) (flagRows hF v P z f χ l).det) =
      flagInput hF v P z l + w * v.resPrime.val^l.1.val := by
  have h := flagRows_live hF v P hw hχ z f hz l
  rw [flagRows,flagMark_det,map_mul] at h ⊢
  rw [price_mul (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2,
    (teich_weight v P hw hχ _).2.2]
  rfl

variable {v z f} {D : LocalPair F E v.resPrime} {S : Selected v D z f}
  {b : 𝓞 F} (hf : f.Fits b v (fun i => (z i:E)))

include hw hχ hf in
theorem flag_turns {q : E} (hz : (z 0:E) ≠ 0) (hq : (z 1:E) = (z 0:E)*q)
    (B : ∀ i, Wave S χ w i) :
    TurnRows B (realSlot v) (embedCore v hr) (flagRows hF v D.Q z f χ)
      (flagInput hF v D.Q z) (rowDelta v q) := by
  refine ⟨realSlot_inj v,embed_inj v hr,fun m σ => embed_value v hr (m,σ),
    flagRows_live hF v D.Q hw hχ z f hz,fun m σ => flagRows_price hF v D.Q hw hχ z f hz _,?_⟩
  intro m σ
  obtain ⟨g,rfl⟩ := (trueFiber_bijective hF v).2 σ
  refine ⟨D.Q.of (twist g (f.hotVal z)),?_⟩
  simp only [flagRows,flagInput,flagConj_true,embed_value,D.Q.ev_of]
  exact ⟨(flag_pivot hF g hf hz hq).1,(flag_pivot hF g hf hz hq).2,flag_congr hF g hf (B m.val)⟩

end
end Erdos137.Price
#print axioms Erdos137.Price.flag_turns
