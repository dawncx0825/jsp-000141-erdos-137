import PriceDelta
import UpMarkMatrix

namespace Erdos137.Relative
open NumberField Real Erdos364.Relative Scalar
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical Matrix
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2) {v : FinPlace E}
  {D : LocalPair F E v.resPrime} {r : 𝓞 F} {f : Flag F} {z : Fin 2 → 𝓞 E}
  (g : Gal(E/F)) (hf : f.Fits r v (fun i => (z i:E)))

def twist (g : Gal(E/F)) (a : 𝓞 E) :=
  RingOfIntegers.mapRingHom g.symm.toRingEquiv.toRingHom a

theorem slot_twist (v : FinPlace E) (a : 𝓞 E) :
    Price.slotMap v (baseEquiv hF (g,true)) (twist g a) = emb v 1 (a:E) :=
  slot_row hF v g _

theorem slot_fibre (v : FinPlace E) :
    (Price.slotMap v (baseEquiv hF (g,true))).comp (algebraMap F E) =
      (emb v 1).comp (algebraMap F E) := by
  ext x
  rw [RingHom.comp_apply,RingHom.comp_apply,Price.slot_at,baseEquiv_true]
  change emb v 1 (g (algebraMap F E x)) = _
  rw [AlgEquiv.commutes]

include hf in
theorem Wave.mark_congr {S : Selected v D z f} {χ : ℂ_[v.resPrime]} {w : ℝ} {m : ℕ}
    (B : Wave S χ w m) :
    D.Q.eta (m,Price.slotMap v (baseEquiv hF (g,true)))^2 ∣
      D.Q.teich m B.y * D.Q.of (twist g (f.coldVal z)) -
        D.Q.of (twist g (f.hotVal z)) * D.A.map
          (B.B.V + D.P.eta (m,(emb v 1).comp (algebraMap F E)) * B.B.Z) := by
  apply B.congr _ (slot_fibre hF g v)
  rw [slot_twist,slot_twist,f.coe_cold,f.coe_hot,← map_mul,Flag.slope,mul_div_cancel₀ _ hf.1]

include hf in
theorem mark_norm {q : E} (hz : (z 0:E) ≠ 0) (hq : (z 1:E) = (z 0:E)*q) :
    price (Price.slotMap v (baseEquiv hF (g,true))
      (f.pivot (Up.markMatrix q (g,true) 0))) = rowDelta v q := by
  let a := f.pivot ![1,q]
  have hg : f.pivot (Up.markMatrix q (g,true) 0) = g.symm a := by
    change 1*f.β E 1 - g.symm q*f.β E 0 = g.symm (1*f.β E 1 - q*f.β E 0)
    simp only [map_sub,map_mul,map_one,Flag.β,AlgEquiv.commutes]
  have ha : (f.hotVal z:E) = (z 0:E)*a := by
    rw [f.coe_hot]
    change (z 0:E)*f.β E 1 - (z 1:E)*f.β E 0 =
      (z 0:E)*(1*f.β E 1 - q*f.β E 0)
    rw [hq]
    ring
  have hm : v.abv a = max 1 (v.abv q) := by
    apply mul_left_cancel₀ (v.abv.pos hz).ne'
    rw [← map_mul,← ha,f.abv_pivot v z hf,hq,map_mul,mul_max_of_nonneg _ _ (v.abv.nonneg _),mul_one]
  rw [hg,slot_row,price,emb_norm,inv_one,AlgEquiv.one_apply,hm]
  rfl

end
end Erdos137.Relative
#print axioms Erdos137.Relative.Wave.mark_congr
#print axioms Erdos137.Relative.mark_norm
