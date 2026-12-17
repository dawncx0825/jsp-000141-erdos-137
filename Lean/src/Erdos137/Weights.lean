import OAI.NumberTheory.Transcendence.Arith.Place.Product

open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Classical BigOperators

namespace Erdos137.Beal

/-- Collapse a finite-place sum whose summand only depends on the
rational prime. Weight normalization is part of the conclusion. -/
theorem weightedPrimes (K : Type) [Field K] [NumberField K]
    (f : Nat.Primes → ℝ) (hf : Function.HasFiniteSupport f) :
    (∑ᶠ v : FinPlace K, v.place.weight * f v.resPrime) = ∑ᶠ p, f p := by
  let g : Option Nat.Primes → ℝ := fun b => b.elim 0 f
  have hg : Function.HasFiniteSupport g := by
    exact (hf.image some).subset (by
      rintro (_ | p) hp
      · exact False.elim (hp rfl)
      · exact ⟨p,hp,rfl⟩)
  have h := Place.weighted_base K hg
  have h' : Function.HasFiniteSupport (fun v : Place K => v.weight * g v.base) :=
    (Place.hasFiniteSupport_base (K := K) hg).mul_right Place.weight
  rw [Place.finsum_split h',
      finsum_option (f := g) hf] at h
  simpa [g, Place.base, FinPlace.place] using h

end Erdos137.Beal
