import PriceTurnTable
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Finset Matrix Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {β γ α : Type} [Fintype β] [Fintype γ] [LinearOrder γ] [Fintype α]
  {s : β → Slot p K} {R : β → Matrix α α P.R}

theorem deck_sorted (d : Finset γ → β → α → ℕ) (c : γ → ℝ)
    (h : ∀ σ, DeckCharge s R (d (univ.filter (· < σ))) (d (univ.filter (· ≤ σ))) (c σ)) :
    DeckCharge s R (d ∅) (d univ) (∑ σ, c σ) := by
  suffices ∀ S : Finset γ, (∀ a ∈ S, ∀ b, b < a → b ∈ S) →
      DeckCharge s R (d ∅) (d S) (∑ σ ∈ S, c σ) from this univ (by simp)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    by_cases hs : S.Nonempty
    · let m := S.max' hs
      have hm : m ∈ S := max'_mem _ hs
      have hl (a) (ha : a ∈ S) : a ≤ m := le_max' _ a ha
      have h₁ : S.erase m = univ.filter (· < m) := by
        ext i
        simp only [mem_erase,mem_filter,mem_univ,true_and]
        exact ⟨fun h => lt_of_le_of_ne (hl _ h.2) h.1,fun h => ⟨h.ne,hS m hm i h⟩⟩
      have h₂ : S = univ.filter (· ≤ m) := by
        ext i
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨hl i,fun h => h.eq_or_lt.elim (fun he => he.symm ▸ hm) (hS _ hm _)⟩
      have hh := ih (S.erase m) (erase_ssubset hm) (by
        simp only [h₁,mem_filter,mem_univ,true_and]
        exact fun _ ha _ hb => hb.trans ha)
      have hc := h m
      rw [← h₁,← h₂] at hc
      rw [← sum_erase_add _ _ hm]
      exact hh.chain hc
    rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    exact deck_same _ _ _

end
end Erdos137.Price
#print axioms Erdos137.Price.deck_sorted
