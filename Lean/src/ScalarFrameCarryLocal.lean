import ScalarFrameCarryEisenstein
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


namespace Local
open IsLocalRing
variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

abbrev Base := Localization.AtPrime v.asIdeal
abbrev FieldAt := v.asIdeal.ResidueField
abbrev map := algebraMap (𝓞 K) (Base v)

theorem dvr : IsDiscreteValuationRing (Base v) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ v.ne_bot _

theorem image_pow (x : 𝓞 K) (k : ℕ) :
    map v x ∈ maximalIdeal (Base v)^k ↔ x ∈ v.asIdeal^k := by
  rw [← IsLocalization.AtPrime.under_maximalIdeal_pow v.asIdeal (Base v) k]
  rfl

variable {v} {δ : 𝓞 K} (hd : δ ∈ v.asIdeal) (hn : δ ∉ v.asIdeal^2)

include hd hn in
theorem irreducible : Irreducible (map v δ) := by
  have h₁ : map v δ ∈ maximalIdeal (Base v) := by
    simpa only [pow_one] using (image_pow v δ 1).mpr (by simpa using hd)
  refine ⟨h₁,?_⟩
  intro a b hab
  by_contra! ⟨ha : a ∈ maximalIdeal (Base v),hb : b ∈ maximalIdeal (Base v)⟩
  apply hn
  rw [← image_pow,hab,pow_two]
  exact Ideal.mul_mem_mul ha hb

def uniform : Uniform (Base v) (FieldAt v) where
  T := map v δ
  ne := (irreducible hd hn).ne_zero
  reduce := residue (Base v)
  onto := residue_surjective
  zero := by
    let _ := dvr v
    intro x
    rw [residue_eq_zero_iff,(irreducible hd hn).maximalIdeal_eq,Ideal.mem_span_singleton]

theorem card (v : FinPlace K) : Nat.card (FieldAt v) = v.resPrime.val ^ v.f := by
  let e := Equiv.ofBijective _ v.asIdeal.bijective_algebraMap_quotient_residueField
  rw [← Nat.card_congr e,← v.absNorm_eq,Ideal.absNorm_apply]
  rfl

theorem finite (v : FinPlace K) : Finite (FieldAt v) := by
  refine (Nat.card_pos_iff.mp ?_).2
  rw [card]
  exact pow_pos v.resPrime.property.pos _

variable {n : ℕ}

abbrev Ext (n : ℕ) := Root.Ext (uniform hd hn) n

theorem domain (hp : 0 < n) : IsDomain (Ext hd hn n) := by
  let _ := dvr v
  exact Root.domain _ hp

def model (hp : 0 < n) : Model K n δ (Ext hd hn n) (FieldAt v) :=
  Root.model (uniform hd hn) (map v) δ hp v.asIdeal.algebraMap_residueField_surjective rfl

end Local

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
