import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false

namespace Erdos364.Relative
open NumberField Module Matrix Finset

variable {F L : Type*} [Field F] [NumberField F] [Field L] [CharZero L] [IsAlgClosed L]

theorem root_trace {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2) :
    Algebra.trace ℤ (𝓞 F) r = 0 := by
  classical
  have hcard : (univ : Finset (F →+* ℂ)).card = 2 := by
    rw [card_univ, Embeddings.card,hF]
  obtain ⟨σ,τ,hne,heq⟩ := card_eq_two.mp hcard
  have hs : (Algebra.trace ℤ (𝓞 F) r : ℂ) = σ r + τ r := by
    rw [← Rat.cast_intCast, Algebra.coe_trace_int,← eq_ratCast (algebraMap ℚ ℂ),
      trace_eq_sum_embeddings ℂ]
    rw [← Equiv.sum_comp (RingHom.equivRatAlgHom F ℂ), heq,
      sum_pair hne]
    rfl
  have hn (φ : F →+* ℂ) : φ r ^ 2 = 3 := by
    change φ (algebraMap (𝓞 F) F r) ^ 2 = 3
    rw [← map_pow, ← map_pow, hr]
    rw [map_ofNat,map_ofNat]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hn σ).trans (hn τ).symm) with h|h
  · have ht : (Algebra.trace ℤ (𝓞 F) r)^2 = 12 := by
      apply Int.cast_injective (α:=ℂ)
      push_cast
      rw [hs,h,← two_mul,mul_pow,hn]
      norm_num
    generalize Algebra.trace ℤ (𝓞 F) r = t at *
    have hl : -3 ≤ t := by by_contra!; nlinarith
    have hu : t ≤ 3 := by by_contra!; nlinarith
    interval_cases t <;> norm_num at ht
  · rw [h, neg_add_cancel] at hs
    exact Int.cast_eq_zero.mp hs

private theorem index_sq {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2) :
    ∃ z : ℤ, z^2 * discr F = 12 := by
  let b : Basis (Fin 2) ℤ (𝓞 F) := (Module.finBasis ℤ (𝓞 F)).reindex
    (finCongr ((RingOfIntegers.rank F).trans hF))
  let w : Fin 2 → 𝓞 F := ![1,r]
  have he := Algebra.discr_of_matrix_vecMul b (b.toMatrix w)
  rw [b.toMatrix_map_vecMul,NumberField.discr_eq_discr] at he
  refine ⟨_,he.symm.trans ?_⟩
  have hon : Algebra.trace ℤ (𝓞 F) 1 = 2 := by
    simpa [RingOfIntegers.rank,hF] using Algebra.trace_algebraMap (S:=𝓞 F) (1:ℤ)
  have hth : Algebra.trace ℤ (𝓞 F) 3 = 6 := by
    simpa [RingOfIntegers.rank,hF] using Algebra.trace_algebraMap (S:=𝓞 F) (3:ℤ)
  rw [Algebra.discr_def,det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,w,
    ← sq, hr, hon, hth, root_trace hr hF]

/-- The basis 1,r has discriminant 12, and the index cannot be 2 by
the real quadratic Minkowski lower bound. -/
theorem quadratic_discr {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2) :
    discr F = 12 := by
  obtain ⟨a,h⟩ := index_sq hr hF
  have hp : 0 < discr F := pos_of_mul_pos_right (by rw [h]; decide) (sq_nonneg a)
  have hc : InfinitePlace.nrComplexPlaces F = 0 := by
    have hlim := InfinitePlace.card_add_two_mul_card_eq_rank F
    have hs := NumberField.sign_discr F
    rw [Int.sign_eq_one_of_pos hp] at hs
    by_contra hn
    rw [show InfinitePlace.nrComplexPlaces F = 1 by omega] at hs
    norm_num at hs
  have hl := NumberField.abs_discr_ge' F
  rw [hF,hc,abs_of_pos hp] at hl
  norm_num [Nat.factorial] at hl
  have h4 : 4 ≤ discr F := by exact_mod_cast hl
  have hle : a^2 ≤ 3 := by nlinarith
  have h1 : -1 ≤ a := by by_contra!; nlinarith
  have h2 : a ≤ 1 := by by_contra!; nlinarith
  interval_cases a <;> norm_num at h <;> assumption

end Erdos364.Relative
