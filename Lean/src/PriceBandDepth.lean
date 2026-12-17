import PriceDense
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField Real Scalar Erdos137.Relative Erdos364.Relative
open scoped Classical
noncomputable section
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  (v : FinPlace K) (P : Prism v.resPrime K)

def weightedTop (f : Flag F) (n : ℕ) (a : ℝ) (i : Fin (n+1)) :=
  a + ((i.val:ℝ)-n/2)*f.w

theorem centered_le (n : ℕ) (i : Fin (n+1)) : |(i.val:ℝ)-n/2| ≤ n/2 := by
  have h : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i.val],by linarith⟩

theorem top_le (f : Flag F) (n : ℕ) (a : ℝ) (i : Fin (n+1)) :
    a - (n:ℝ)/2*f.w ≤ weightedTop f n a i ∧ weightedTop f n a i ≤ a + (n:ℝ)/2*f.w := by
  have h := mul_le_mul_of_nonneg_right (centered_le n i) f.w_nonneg
  rw [← abs_of_nonneg f.w_nonneg,← abs_mul] at h
  rw [abs_of_nonneg f.w_nonneg] at h
  unfold weightedTop
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem band_weight (f : Flag F) (n : ℕ) (a ω ρ ε : ℝ) (D : Band)
    (hω : 0 ≤ ω) (he : 0 < ε) (hρ : |ω-D.lo*f.w| ≤ ρ)
    (ha : (n:ℝ)/2*(ω+ρ) ≤ D.lo*a) :
    ∃ x : P.R, P.isTeich x ∧ x ≠ 0 ∧ P.w (0,emb v 1) x ≤ D.lo*a ∧
      (∀ i, P.w (0,emb v 1) x + (i.val:ℝ)*ω ≤ D.lo * weightedTop f n a i) ∧
      D.lo*a - ((n:ℝ)/2*ρ + ε) ≤ P.w (0,emb v 1) x + n/2*ω := by
  obtain ⟨x,hx,hn,hl,hu⟩ := weight_from_below v P (sub_nonneg.mpr ha) he
  have h₀ := (abs_nonneg _).trans hρ
  refine ⟨x,hx,hn,hl.trans (sub_le_self _ (by positivity)),?_,by linarith only [hu]⟩
  intro i
  have hh := mul_le_mul (centered_le n i) hρ (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hh
  unfold weightedTop
  linarith only [(abs_le.mp hh).2,hl]

end
end Erdos137.Price
#print axioms Erdos137.Price.band_weight
