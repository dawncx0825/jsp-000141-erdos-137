/-
The error scale and flexible endpoints follow OpenAI math d8a83e95,
OAI/NumberTheory/Beal/PrimeEstimate/ErrorTerm.lean, Apache License 2.0.
-/
import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm

namespace Erdos364.Relative
open Real Filter OAI.NumberTheory.Beal.PrimeEstimate
open scoped Classical

/-- Primes splitting in the real quadratic base of discriminant 12. -/
def split12 (p : Nat.Primes) : Prop := p.val % 12 = 1 ∨ p.val % 12 = 11

/-- Primes inert in the real quadratic base of discriminant 12. -/
def inert12 (p : Nat.Primes) : Prop := p.val % 12 = 5 ∨ p.val % 12 = 7

/-- The two estimates needed for either of the two unramified classes. -/
structure PrimeResult (S : Nat.Primes → Prop) : Prop where
  theta : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    |(∑ p ∈ (primes x).filter S, log p.val) - exp x/2| ≤ exp (x - c * √x)
  mertens : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∀ y : ℝ, x ≤ y → ∀ s : Finset Nat.Primes,
      (∀ p : Nat.Primes, x < log p.val → log p.val < y → p ∈ s) →
      (∀ p ∈ s, x ≤ log p.val ∧ log p.val ≤ y) →
      |(∑ p ∈ s.filter S, log p.val / p.val) - (y - x)/2| ≤ exp (-c * √x)

end Erdos364.Relative
