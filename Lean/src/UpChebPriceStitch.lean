import UpChebPriceSparse
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up Erdos137.Price
open NeutralSubstitution (logBand logBand_lo logBand_hi)
open scoped Topology Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {b : ℝ} (m : Mesh b) (V : Actual E) (σ : Gal(E/ℚ))
    {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)

inductive earnsOn (v : FinPlace E) : Band → ℝ → Prop
  | single {D r} (h : earns m V σ D v r) : earnsOn v D r
  | join {D D₁ D₂ : Band} {r₁ r₂} (hl : D.lo = D₁.lo) (ha : D₁.hi = D₂.lo)
      (hu : D.hi = D₂.hi) (h₁ : earnsOn v D₁ r₁) (h₂ : earnsOn v D₂ r₂) :
      earnsOn v D (r₁ + r₂)

def returns (a : ℝ) (D : Band) : Prop :=
  ∀ U : Finset (FinPlace E), covered U b D →
    ∃ f : FinPlace E → ℝ, (∀ v, earnsOn m V σ v D (f v)) ∧ a * D.len ≤ weighted U f

variable {m V σ}
omit [IsGalois ℚ E] in
theorem covered.mono {D D' : Band} {U : Finset (FinPlace E)} (h : covered U b D)
    (hb : 0 < b) (h' : D' ≤ D) : covered U b D' := by
  intro v hv
  obtain ⟨hl,hu⟩ := Band.le_iff.mp h'
  obtain ⟨h₁,h₂⟩ := mem_oldPrimes.mp hv
  exact h v (mem_oldPrimes.mpr ⟨(log_le_log (div_pos D.pos hb)
    (div_le_div_of_nonneg_right hl hb.le)).trans_lt h₁,h₂.trans (log_le_log D'.hi_pos hu)⟩)

omit [IsGalois ℚ E] in
theorem returns.join {a : ℝ} {D D₁ D₂ : Band} (hl : D.lo = D₁.lo) (ha : D₁.hi = D₂.lo)
    (hu : D.hi = D₂.hi) (h₁ : returns m V σ a D₁) (h₂ : returns m V σ a D₂) :
    returns m V σ a D := by
  intro U hm
  have hb := zero_lt_one.trans ((m.lt 1 m.start).trans_le (m.top 1 m.start))
  obtain ⟨f,hf,hv⟩ := h₁ U (hm.mono hb (Band.le_iff.mpr
    ⟨hl.le,ha.le.trans (D₂.lt.le.trans hu.ge)⟩))
  obtain ⟨g,hg,hw⟩ := h₂ U (hm.mono hb (Band.le_iff.mpr
    ⟨hl.le.trans (D₁.lt.le.trans ha.le),hu.ge⟩))
  refine ⟨fun v => f v + g v,fun v => .join hl ha hu (hf v) (hg v),?_⟩
  rw [show D.len = D₁.len + D₂.len by simp only [Band.len_eq,hl,hu,ha];ring,mul_add,
    weighted]
  simp_rw [mul_add,sum_add_distrib]
  exact add_le_add hv hw

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.returns.join
