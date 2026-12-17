import Erdos137.Input

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Classical BigOperators

namespace Erdos137.Beal
variable (K : Type) [Field K] [NumberField K]

theorem finiteScale (n : ℕ) :
    (∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv (n : K))) = -Real.log n := by
  have h := Place.product_formula (n : K)
  have hf : Function.HasFiniteSupport
      (fun v : Place K => v.weight * Real.log (v.abv (n : K))) :=
    (Place.hasFiniteSupport_log (n : K)).mul_right Place.weight
  rw [Place.finsum_split hf] at h
  have he : (∑ w : InfinitePlace K, (Place.inf w).weight *
      Real.log ((Place.inf w).abv (n : K))) = Real.log n := by
    have hw (w : InfinitePlace K) : (Place.inf w).abv (n : K) = (n : ℝ) :=
      InfinitePlace.map_natCast w n
    simp only [hw, ← Finset.sum_mul, Place.sum_weight_inf, one_mul]
  rw [he] at h
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)

theorem pointDelta (v : FinPlace K) (X n : ℤ) :
    delta v (point (K := K) X n) = -Real.log (v.abv (n : K)) := by
  have hx : v.abv (X : K) ≤ 1 := by simpa using v.abv_le_one (X : 𝓞 K)
  have h : v.abv ((n:K)*X) ≤ v.abv (n:K) := by
    rw [map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) hx
  change -Real.log (max (v.abv ((n:K)*X)) (v.abv (n:K))) = _
  rw [max_eq_right h]

theorem deltaSum (B : BlockData) (n : ℕ) (hn : (n:ℤ) ≠ 0)
    {d : ℕ} (pad : Fin d → Fin 2 → ℤ) :
    (∑ᶠ v : FinPlace K, v.place.weight * (blockInput K B n hn pad).δ v) = Real.log n := by
  have e (v : FinPlace K) :
      (blockInput K B n hn pad).δ v = -Real.log (v.abv (n:K)) := by
    change delta v (fun i => (intRow K (B.a+B.m) n i : K)) = _
    rw [intRow_val, pointDelta, Int.cast_natCast]
  simp only [e, mul_neg, finsum_neg_distrib, finiteScale, neg_neg]

end Erdos137.Beal
