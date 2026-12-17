import PriceFlagMark
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Matrix Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : FinPlace E) (P : Prism v.resPrime E) {χ : ℂ_[v.resPrime]} {w : ℝ}
  (hw : 0 ≤ w) (hχ : ‖χ‖ = Real.exp (-w))

include hw hχ in
theorem teich_weight (s : Slot v.resPrime E) :
    P.teich 0 χ ≠ 0 ∧ P.w s (P.teich 0 χ) = w ∧
      price (P.ev s (P.teich 0 χ)) = w * v.resPrime.val^s.1 := by
  have h₀ : ‖χ‖ ≤ 1 := by rw [hχ];exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  have hn : χ ≠ 0 := norm_pos_iff.mp (hχ.symm ▸ Real.exp_pos _)
  have he : P.w s (P.teich 0 χ) = w := by
    rw [P.teich_w (P.isTeich_teich ..) s (0,s.2),Prism.w,P.ev_teich _ _ _ h₀,hχ,
      Real.log_exp,neg_neg,pow_zero,div_one]
  refine ⟨fun e => hn ((P.ev_teich 0 s.2 _ h₀).symm.trans (by rw [e,map_zero])),he,?_⟩
  have hp : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.prop.pos
  exact (div_eq_iff (by positivity : (v.resPrime.val:ℝ)^s.1 ≠ 0)).mp he

variable {v} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} {S : Selected v D z f}
  [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  (g : Gal(E/F)) {r : 𝓞 F} (hf : f.Fits r v (fun i => (z i:E)))

include hf in
theorem flag_congr {m : ℕ} (B : Wave S χ w m) (a b : D.Q.R) :
    D.Q.eta (m,slotMap v (baseEquiv hF (g,true)))^2 ∣
      D.Q.teich m B.y * (flagMark g f z v D.Q χ 0 0 * a + flagMark g f z v D.Q χ 0 1 * b) -
        D.Q.of (twist g (f.hotVal z)) * B.B.liftedRow D.A a b := by
  obtain ⟨u,hu⟩ := Wave.mark_congr hF g hf B
  refine ⟨u*b,?_⟩
  rw [← mul_assoc,← hu,(flagMark_top ..).1,(flagMark_top ..).2,
    ShiftedJet.liftedRow,B.coeff,map_mul,D.teich,D.teich,map_add,map_mul,Along.factor]
  ring

include hf in
theorem flag_pivot {q : E} (hz : (z 0:E) ≠ 0) (hq : (z 1:E) = (z 0:E)*q) :
    let s := slotMap v (baseEquiv hF (g,true))
    s (twist g (f.hotVal z)) ≠ 0 ∧ price (s (twist g (f.hotVal z))) =
      price (s (twist g (z 0))) + rowDelta v q := by
  dsimp only
  rw [slot_twist,slot_twist]
  have hh := f.abv_pivot v z hf
  rw [hq,map_mul,← mul_one (v.abv (z 0))] at hh
  have hm : v.abv (f.hotVal z) = v.abv (z 0) * max 1 (v.abv q) := by
    rw [mul_max_of_nonneg _ _ (v.abv.nonneg _),mul_one]
    simpa using hh
  have h₀ := v.abv.pos hz
  have h₁ : 0 < max 1 (v.abv q) := lt_of_lt_of_le one_pos (le_max_left _ _)
  constructor
  · rw [← norm_pos_iff,emb_norm,inv_one,AlgEquiv.one_apply,hm]
    exact mul_pos h₀ h₁
  rw [price,price,emb_norm,emb_norm,inv_one,AlgEquiv.one_apply,AlgEquiv.one_apply,hm,
    Real.log_mul h₀.ne' h₁.ne',neg_add]
  rfl

end
end Erdos137.Price
#print axioms Erdos137.Price.flag_congr
#print axioms Erdos137.Price.flag_pivot
