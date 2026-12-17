import UpChebPriceUnion
import UpChebPriceMean
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up Erdos137.Price
open NeutralSubstitution (logBand logBand_lo logBand_hi)
open scoped Topology Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {b : ℝ} (m : Mesh b) (V : Actual E) (σ : Gal(E/ℚ))
    {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)

open Erdos137.Relative Erdos137.Taps.Panel WindowPrice
open NeutralSubstitution (prime_pos prime_log_pos)

omit [IsGalois ℚ E] in
theorem old_cross (U : Finset (FinPlace E)) (W : WindowPrice.System E)
    (R : Reading E) (k e cap old err y : ℝ) (g : FinPlace E → ℝ)
    (he : 0 ≤ k*e)
    (hb : weighted U (fun v => log v.resPrime.val / v.resPrime.val) ≤ cap)
    (hy : y ≤ weighted U g)
    (hl : ∀ v ∈ U, g v - (k * (log v.resPrime.val / v.resPrime.val))*e ≤
      R.cold W - R.warm W v)
    (h : (old-err)*R.scale + k*e*cap ≤ y) :
    old-err ≤ lossOn R W U := by
  have h₁ := sum_le_sum (s:=U) fun v hv => mul_le_mul_of_nonneg_left
    (hl v hv) v.place.weight_pos.le
  have h₂ : (∑ v ∈ U, v.place.weight * (g v - k * (log v.resPrime.val / v.resPrime.val)*e)) =
      weighted U g - k * e * weighted U (fun v => log v.resPrime.val / v.resPrime.val) := by
    unfold weighted
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [h₂] at h₁
  rw [lossOn,le_div_iff₀ R.scale_pos]
  exact ((le_sub_iff_add_le.mpr h).trans
    (sub_le_sub hy (mul_le_mul_of_nonneg_left hb he))).trans h₁

theorem old_scale (p : Nat.Primes) {k c H : ℝ} (hc : 1 ≤ c*(k*H)) :
    log p.val ≤ p.val*c*(k*(log p.val/p.val)*H) := by
  have hp := prime_pos p
  calc
    _ ≤ log p.val * (c*(k*H)) :=
      le_mul_of_one_le_right (prime_log_pos p).le hc
    _ = _ := by field_simp

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.old_cross
