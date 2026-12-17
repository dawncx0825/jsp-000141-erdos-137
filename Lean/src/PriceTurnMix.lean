import PriceTurnOrder
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Finset Matrix Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {β α : Type} [Fintype β] [Fintype α]
  {s : β → Slot p K} {R : β → Matrix α α P.R}

theorem deck_mix (d : ℕ → β → α → ℕ) (x a b c q : ℝ)
    (h : DeckCharge s R (d 0) (d 1) ((a+c)/q))
    (h' : DeckCharge s R (d 1) (d 2) ((b+c)/q)) :
    DeckCharge s R (d 0) (d (bandLevel x))
      (mixedRate (fun _ => a) (fun _ => a+b) x/q + (bandLevel x:ℝ)*(c/q)) := by
  by_cases hh : x ∈ Set.Ioc (3/10:ℝ) 1
  · have hl : x ∈ Set.Ioc (3/25:ℝ) 1 := ⟨lt_trans (by norm_num) hh.1,hh.2⟩
    have hn : x ∉ Set.Ioc (3/25:ℝ) (3/10) := fun hn => hh.1.not_ge hn.2
    simp only [mixedRate,bandLevel,Set.indicator,ite_eq_left hh,ite_eq_left hl,ite_eq_right hn,
      zero_add,Nat.cast_add,Nat.cast_one]
    apply (h.chain h').weak
    exact le_of_eq (by ring)
  by_cases hl : x ∈ Set.Ioc (3/25:ℝ) 1
  · have he : x ∈ Set.Ioc (3/25:ℝ) (3/10) := ⟨hl.1,le_of_not_gt (fun q => hh ⟨q,hl.2⟩)⟩
    simpa [mixedRate,bandLevel,Set.indicator,he,hl,hh,add_div] using h
  have hn : x ∉ Set.Ioc (3/25:ℝ) (3/10) := fun hn => hl ⟨hn.1,hn.2.trans (by norm_num)⟩
  simpa [mixedRate,bandLevel,Set.indicator,hn,hl,hh] using deck_same s R (d 0)

end
end Erdos137.Price
#print axioms Erdos137.Price.deck_mix
