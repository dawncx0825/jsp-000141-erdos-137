import PriceProjection
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Frobenius

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {M p : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (P : Ideal (𝓞 E)) [P.IsPrime] [Finite (𝓞 E ⧸ P)]

abbrev frob := arithFrobAt ℤ Gal(E/ℚ) P
abbrev inertia := P.inertia Gal(E/ℚ)

theorem frob_spec : IsArithFrobAt ℤ (frob P) P := IsArithFrobAt.arithFrobAt _ _ _

variable [P.LiesOver (Ideal.span {(p:ℤ)})]

theorem residue_size (p : ℕ) [P.LiesOver (Ideal.span {(p:ℤ)})] :
    Nat.card (ℤ ⧸ P.under ℤ) = p := by
  rw [← Ideal.over_def P (Ideal.span {(p:ℤ)}),Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
    Nat.card_zmod]

theorem excludes (hp : p.Prime) (hne : p ≠ M) (hm : M.Prime) : (M : 𝓞 E) ∉ P := by
  intro h
  have he : (M:ℤ) ∈ P.under ℤ := (Ideal.mem_under _ _).mpr (by simpa)
  rw [← Ideal.over_def P (Ideal.span {(p:ℤ)}),Ideal.mem_span_singleton] at he
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hm).mp (by exact_mod_cast he))

include hζ hm in
theorem frob_apply (hp : p.Prime) (hne : p ≠ M) {σ : Gal(E/ℚ)}
    (h : IsArithFrobAt ℤ σ P) : σ ζ = ζ^p := by
  have he := AlgHom.IsArithFrobAt.apply_of_pow_eq_one h hζ.toInteger_isPrimitiveRoot.pow_eq_one
    (excludes P hp hne hm)
  rw [residue_size P p] at he
  exact congrArg (fun z : 𝓞 E => (z:E)) he

include hζ hm in
theorem inertia_apply (hp : p.Prime) (hne : p ≠ M) (σ : inertia P) :
    σ.val ζ = ζ := by
  have hh : IsArithFrobAt ℤ (frob P * σ.val) P := by
    intro x
    change (frob P * σ.val) • x - x ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P
    rw [mul_smul]
    rw [← Ideal.Quotient.eq]
    have he := Ideal.Quotient.eq.mpr ((frob_spec P) (σ.val • x))
    refine he.trans ?_
    rw [map_pow,map_pow]
    exact congrArg (fun z : 𝓞 E ⧸ P => z ^ Nat.card (ℤ ⧸ P.under ℤ))
      (Ideal.Quotient.eq.mpr (σ.property x))
  exact (frob P).injective ((frob_apply hζ hm P hp hne hh).trans
    (frob_apply hζ hm P hp hne (frob_spec P)).symm)

include hζ hm in
theorem frob_label (hp : p.Prime) (hne : p ≠ M) (k : ℕ) (σ : inertia P) (g : Gal(E/ℚ)) :
    expo hζ ((frob P)^k*σ.val*g) = (p^k * expo hζ g)%M := by
  have ht : ∀ d : ℕ, ((frob P)^d) ζ = ζ^(p^d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ,AlgEquiv.mul_apply,frob_apply hζ hm P hp hne (frob_spec P),map_pow,ih,
        ← pow_mul,pow_succ]
  have he : ζ^expo hζ ((frob P)^k*σ.val*g) = ζ^(p^k * expo hζ g) := by
    rw [show ζ ^ expo hζ ((frob P)^k*σ.val*g) = _ from hζ.autToPow_spec ℚ _,
      AlgEquiv.mul_apply,← hζ.autToPow_spec ℚ g,map_pow,AlgEquiv.mul_apply,
      inertia_apply hζ hm P hp hne σ,ht,pow_mul]
    rfl
  rw [(hζ.isOfFinOrder (NeZero.ne M)).pow_inj_mod,← hζ.eq_orderOf,
    Nat.mod_eq_of_lt (bounds hζ hm.one_lt _).2] at he
  exact he

end
end Erdos137.Price
#print axioms Erdos137.Price.frob_label
