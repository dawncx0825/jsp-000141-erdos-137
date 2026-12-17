import GeomHermiteWeights
import GeomHermiteScale
import GeomHermiteQ

/- S §A.4, Hermite estimate in the entrywise form needed by matrix_at_place.
   No truncation box assumption is needed for the first estimate. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal.Gauss Real Finset
variable {ν : Type} [Fintype ν]

theorem entry_norm (C b : ℝ) (hb : 0 < b) (y : ν → ℂ) (Z : ν → ν → ℂ)
    (hs : ∀ i j, Z i j = Z j i) (hp : Positive (scaled C Z)) (v : ν → ℂ)
    (hv : ∀ i, linear C y i = v i + act (scaled C Z) (bar v) i) (d : ν →₀ ℕ) :
    exp (-b * charge C b d) * ‖entry ((2 * (b : ℂ))⁻¹) y Z d‖ ≤
      exp (b * cost v (linear C y)/2 + loss d) := by
  rw [entry, norm_mul, Complex.norm_natCast]
  refine product_bound C hb d (norm_nonneg _) ?_
  apply exp_cauchy _ (quad_const _ _ _) d _ (fun i => radius_nonneg _ _ _)
  exact real_bound C b hb y Z hs hp v hv d

theorem entry_norm_uniform (C b : ℝ) (hb : 0 < b) (y : ν → ℂ) (Z : ν → ν → ℂ)
    (hs : ∀ i j, Z i j = Z j i) (hz : Strict (scaled C Z))
    (d : ν →₀ ℕ) {N : ℝ} (hN : 1 ≤ N) (hd : ∀ i, (d i : ℝ) ≤ N) :
    exp (-b * charge C b d) * ‖entry ((2 * (b : ℂ))⁻¹) y Z d‖ ≤
      exp (b * Q (scaled C Z) hz (linear C y)/2 + Fintype.card ν * (1 + log N)) := by
  refine (entry_norm C b hb y Z hs hz.positive _ (solution_spec _ hz _) d).trans ?_
  exact exp_le_exp.mpr (add_le_add le_rfl (loss_le d hN hd))

theorem eval_bound {A : Type} [CommRing A] [Algebra ℚ A]
    (σ : A →+* ℂ) (a : A) (y : ν → A) (Z : ν → ν → A) (hs : ∀ i j, Z i j = Z j i)
    (C b : ℝ) (hb : 0 < b) (ha : σ a = (2 * (b : ℂ))⁻¹)
    (hz : Strict (scaled C (fun i j => σ (Z i j))))
    (d : ν →₀ ℕ) {N : ℝ} (hN : 1 ≤ N) (hd : ∀ i, (d i : ℝ) ≤ N) :
    exp (-b * charge C b d) * ‖σ (entry a y Z d)‖ ≤
      exp (b * Q _ hz (linear C (fun i => σ (y i)))/2 + Fintype.card ν * (1 + log N)) := by
  rw [map_entry, ha]
  exact entry_norm_uniform C b hb _ _ (fun i j => congrArg σ (hs i j)) hz d hN hd

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.eval_bound
