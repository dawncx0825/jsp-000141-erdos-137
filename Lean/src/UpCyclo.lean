import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Basic

namespace Erdos137.Up
open NumberField IntermediateField
open scoped Classical
noncomputable section
variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
  {E : Type} [Field E] [NumberField E] [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}

omit [IsGalois ℚ K] in
theorem generates [IsCyclotomicExtension {M} K E] (hζ : IsPrimitiveRoot ζ M) :
    IntermediateField.adjoin K ({ζ} : Set E) = ⊤ := by
  apply IntermediateField.toSubalgebra_injective
  rw [IntermediateField.top_toSubalgebra,
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun b _ => Algebra.IsAlgebraic.isAlgebraic b)]
  exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ

theorem galois (hζ : IsPrimitiveRoot ζ M) (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) :
    IsGalois ℚ E := by
  let ι := IsScalarTower.toAlgHom ℚ K E
  let A := ι.fieldRange
  let B := IntermediateField.adjoin ℚ {b : E | ∃ m ∈ ({M} : Set ℕ), m ≠ 0 ∧ b^m = 1}
  have : Normal ℚ A := Normal.of_algEquiv ι.equivFieldRange
  have : IsCyclotomicExtension {M} ℚ B :=
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot {M} ℚ E
      (by rintro m (rfl : m = M) _; exact ⟨ζ,hζ⟩)
  have : IsGalois ℚ B := IsCyclotomicExtension.isGalois {M} ℚ B
  have hab : A ⊔ B = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∈ IntermediateField.adjoin K ({ζ} : Set E) := by rw [hg]; trivial
    refine IntermediateField.adjoin_induction K (p:=fun x _ => x ∈ A ⊔ B) ?_ ?_ ?_ ?_ ?_ hx
    · rintro _ rfl
      exact (le_sup_right : B ≤ A ⊔ B) (IntermediateField.subset_adjoin ℚ _
        ⟨M,Set.mem_singleton _,NeZero.ne _,hζ.pow_eq_one⟩)
    · exact fun k => (le_sup_left : A ≤ A ⊔ B) (show ι k ∈ A from ⟨k,rfl⟩)
    · exact fun _ _ _ _ hx hy => add_mem hx hy
    · exact fun _ _ hx => inv_mem hx
    · exact fun _ _ _ _ hx hy => mul_mem hx hy
  have hn : Normal ℚ (↥(A ⊔ B)) := inferInstance
  rw [hab] at hn
  have : Normal ℚ E := Normal.of_algEquiv (h:=hn) IntermediateField.topEquiv
  exact ⟨⟩

end
end Erdos137.Up
#print axioms Erdos137.Up.generates
#print axioms Erdos137.Up.galois
