import Erdos137.Local
import Mathlib.Tactic.FinCases

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Classical BigOperators
namespace Erdos137.Beal

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem oneDirection [CharZero K] (z : Fin 2 → K) (hz : z ≠ 0) :
    ∃ i : ℤ, ∀ j : ℤ, (j : K) * z 1 = z 0 → j = i := by
  by_cases h : ∃ i : ℤ, (i : K) * z 1 = z 0
  · obtain ⟨i,hi⟩ := h
    have hn : z 1 ≠ 0 := by
      intro he
      rw [he, mul_zero] at hi
      apply hz
      funext j
      fin_cases j
      · exact hi.symm
      · exact he
    refine ⟨i,fun j hj => ?_⟩
    exact Int.cast_injective (α := K) (mul_right_cancel₀ hn (hj.trans hi.symm))
  · exact ⟨0,fun j hj => (h ⟨j,hj⟩).elim⟩

/-- Each direction can lose at most one index class of weighted mass. -/
theorem stableOfFibers (b : Band) (flag : FinPlace K → Flag)
    (s : Finset (FinPlace K)) (idx : FinPlace K → ℤ)
    (off : ∀ v ∉ s, (flag v).w = 0)
    (cross : ∀ v ∈ s, ∀ z : Fin 2 → K,
      (flag v).cross z = 0 → (idx v : K) * z 1 = z 0)
    (M : ℝ)
    (fiber : ∀ i : ℤ, (∑ v ∈ s, if idx v = i then v.place.weight * (flag v).w else 0) ≤ M)
    (h : 2*b.width < (∑ v ∈ s, v.place.weight * (flag v).w) - 2*M) :
    Stable b flag := by
  refine ⟨(∑ v ∈ s, v.place.weight * (flag v).w)/2 - M, by linarith, ?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := oneDirection z hz
  rw [finsum_eq_sum_of_support_subset _ (s := s)]
  · refine le_trans (sub_le_sub_left (fiber i) _) ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro v hv
    by_cases he : (flag v).cross z = 0
    · rw [ite_eq_left he, ite_eq_left (hi _ (cross v hv z he))]
      exact le_of_eq (by ring)
    rw [ite_eq_right he]
    split
    · linarith [mul_nonneg v.place.weight_pos.le (flag v).w_nonneg]
    · exact le_of_eq (by ring)
  · intro v hv
    by_contra hn
    apply hv
    simp [off v hn]

omit [NumberField K] in
theorem atIndex_cross (i : ℤ) (w c : ℝ) (hw : 0 ≤ w) (hc : 0 ≤ c)
    (z : Fin 2 → K) (h : (atIndex i w c hw hc).cross z = 0) :
    (i : K) * z 1 = z 0 := by
  simpa [Flag.cross, Flag.α, atIndex, sub_eq_zero] using h

end Erdos137.Beal
