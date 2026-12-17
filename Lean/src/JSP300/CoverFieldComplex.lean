import JSP300.CoverField
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic.Linarith

namespace Erdos364.CoverField
open NumberField InfinitePlace

theorem totally_complex {K : Type*} [Field K] {I : K} (hi : I^2 = -1) :
    IsTotallyComplex K := by
  constructor
  intro v
  rw [← not_isReal_iff_isComplex]
  intro h
  have he := congrArg (embedding_of_isReal h) hi
  rw [map_pow,map_neg,map_one] at he
  linarith only [he,sq_nonneg (embedding_of_isReal h I)]

theorem exists_complex (n : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      IsGalois ℚ K ∧ IsTotallyComplex K ∧ ∃ r ζ I z : K, r^2 = 3 ∧
      ζ^2-r*ζ+1 = 0 ∧ I^2 = -1 ∧ z^12-1 = 2*I*n*z^6 ∧ I = 2*ζ-r := by
  obtain ⟨K,f,nf,hg,r,ζ,I,z,hr,hζ,hI,he,hi⟩ := exists_galois n
  exact ⟨K,f,nf,hg,totally_complex hI,r,ζ,I,z,hr,hζ,hI,he,hi⟩

end Erdos364.CoverField
