import UpChebPriceRoute

/-!
# Statement equivalence with Formal Conjectures (Erdős Problem 137)

Reference:
- `google-deepmind/formal-conjectures` commit `44b2fec0f6569f6c28d3f21218df1d903f960496`
  - `FormalConjectures/ErdosProblems/137.lean`, lines 31–38:
    `@[category research open, question, AMS 11]`
    `theorem erdos_137 : ∃ k ≥ 3, ∃ n, (∏ x ∈ Finset.Ioc n (n + k), x).Powerful := by sorry`
  - `FormalConjecturesForMathlib/Data/Nat/Full.lean`:
    `def Nat.Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n`
    `abbrev Nat.Powerful : ℕ → Prop := (2).Full`
  - `FormalConjecturesUtil/Attributes/Basic.lean`:
    `@[question]` records a yes-or-no question whose answered form is the statement unchanged
    for a yes, or negated with `¬` for a no.
-/

namespace Erdos137.FinalClose.FCNat

/-- Exact copy of `Nat.Full` from `FormalConjecturesForMathlib/Data/Nat/Full.lean`. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

/-- Exact copy of `Nat.Powerful` from `FormalConjecturesForMathlib/Data/Nat/Full.lean`. -/
abbrev Powerful : ℕ → Prop := (2).Full

end Erdos137.FinalClose.FCNat

namespace Erdos137.FinalClose

open Finset

/-- The question proposition from `FormalConjectures/ErdosProblems/137.lean`, line 37. -/
def formalConjectures_erdos_137_question : Prop :=
  ∃ k ≥ 3, ∃ n, FCNat.Powerful (∏ x ∈ Finset.Ioc n (n + k), x)

/-- Exact equivalence between `Erdos137.Powerful` and Formal Conjectures' `Nat.Powerful`. -/
theorem powerful_iff_fcPowerful (N : ℕ) :
    Erdos137.Powerful N ↔ FCNat.Powerful N :=
  Iff.rfl

/-- Equivalence with the prose definition "whenever `p ∣ N` (for prime `p`), `p ^ 2 ∣ N`". -/
theorem fcPowerful_iff_prime_dvd (N : ℕ) :
    FCNat.Powerful N ↔ ∀ p : ℕ, p.Prime → p ∣ N → p ^ 2 ∣ N := by
  constructor
  · intro h p hp hd
    by_cases hN : N = 0
    · subst hN; exact dvd_zero _
    · exact h p (hp.mem_primeFactors hd hN)
  · intro h p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact h p hp' hd

/-- Exact equivalence between `Erdos137.negative_of_stages`'s conclusion and the
negated (`@[question]` = "No") Formal Conjectures statement of Erdős Problem 137. -/
theorem StatementCheck :
    (¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Erdos137.Powerful (∏ x ∈ Finset.Ioc n (n + k), x)) ↔
      ¬ formalConjectures_erdos_137_question :=
  Iff.rfl

/-- Equivalent universal formulation for all `k ≥ 3` and `n : ℕ`. -/
theorem StatementCheck_forall :
    (¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Erdos137.Powerful (∏ x ∈ Finset.Ioc n (n + k), x)) ↔
      ∀ k ≥ 3, ∀ n : ℕ, ¬ FCNat.Powerful (∏ x ∈ Finset.Ioc n (n + k), x) := by
  constructor
  · intro h k hk n hn
    exact h ⟨k, hk, n, hn⟩
  · rintro h ⟨k, hk, n, hn⟩
    exact h k hk n hn

/-- Equivalent formulation asserting a prime `p ∣ N` with `¬ p^2 ∣ N` for every `Ioc n (n + k)`. -/
theorem StatementCheck_Ioc_witness :
    (¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Erdos137.Powerful (∏ x ∈ Finset.Ioc n (n + k), x)) ↔
      ∀ k ≥ 3, ∀ n : ℕ,
        ∃ p : ℕ, p.Prime ∧ p ∣ (∏ x ∈ Finset.Ioc n (n + k), x) ∧
          ¬ p ^ 2 ∣ (∏ x ∈ Finset.Ioc n (n + k), x) := by
  constructor
  · intro h k hk n
    rw [← Erdos137.block_Ioc]
    exact (Erdos137.simple_iff _).mpr fun hn => h ⟨k, hk, n, by rwa [← Erdos137.block_Ioc]⟩
  · rintro h ⟨k, hk, n, hn⟩
    rw [← Erdos137.block_Ioc] at hn
    exact (Erdos137.simple_iff _).mp (by
      rw [Erdos137.block_Ioc]
      exact h k hk n) hn

/-- Equivalent formulation for consecutive positive integers `a, a+1, ..., a+k-1` (`1 ≤ a`, `3 ≤ k`). -/
theorem StatementCheck_consecutive_positive :
    (¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Erdos137.Powerful (∏ x ∈ Finset.Ioc n (n + k), x)) ↔
      ∀ a k : ℕ, 1 ≤ a → 3 ≤ k →
        ∃ p : ℕ, p.Prime ∧ p ∣ (∏ i ∈ Finset.range k, (a + i)) ∧
          ¬ p ^ 2 ∣ (∏ i ∈ Finset.range k, (a + i)) := by
  exact Erdos137.answer_iff.symm

/-- Direct corollary from `Up.StageRoute` to the Formal Conjectures negative answer. -/
theorem formalConjectures_negative_of_stages (h : Erdos137.Up.StageRoute) :
    ¬ formalConjectures_erdos_137_question :=
  StatementCheck.mp (Erdos137.negative_of_stages h)

end Erdos137.FinalClose

#print axioms Erdos137.FinalClose.powerful_iff_fcPowerful
#print axioms Erdos137.FinalClose.fcPowerful_iff_prime_dvd
#print axioms Erdos137.FinalClose.StatementCheck
#print axioms Erdos137.FinalClose.StatementCheck_forall
#print axioms Erdos137.FinalClose.StatementCheck_Ioc_witness
#print axioms Erdos137.FinalClose.StatementCheck_consecutive_positive
#print axioms Erdos137.FinalClose.formalConjectures_negative_of_stages
