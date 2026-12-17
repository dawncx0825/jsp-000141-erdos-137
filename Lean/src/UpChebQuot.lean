import OAI.NumberTheory.Transcendence.Arith.Galois

namespace Erdos137.PrimeSplit
open NumberField Filter Finset Module OAI.NumberTheory.Transcendence
open scoped Classical Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (ι : E →ₐ[ℚ] qbar)

abbrev ground := (⊥ : IntermediateField ℚ ℂ)

def projection : GQ →* Gal(E/ℚ) :=
  letI := ι.toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom E

theorem projection_eq (g : GQ) (x : E) : ι (projection ι g x) = g (ι x) :=
  letI := ι.toRingHom.toAlgebra
  AlgEquiv.restrictNormal_commutes g E x

theorem projection_onto : Function.Surjective (projection ι) :=
  letI := ι.toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom_surjective _

theorem projection_cts : Continuous (projection ι) := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (hx.algHom ι) g] with h hh
  exact ι.injective ((projection_eq ι h x).trans (hh.trans (projection_eq ι g x).symm))

def quotient : GK ground →* Gal(E/ℚ) := (projection ι).comp (GK ground).subtype

theorem quotient_onto : Function.Surjective (quotient ι) := by
  intro g
  obtain ⟨σ,hσ⟩ := projection_onto ι g
  exact ⟨⟨σ,by rw [ground,GK_bot]; trivial⟩,hσ⟩

theorem quotient_open : IsOpen ((quotient ι).ker : Set (GK ground)) := by
  have hc : Continuous (quotient ι) := (projection_cts ι).comp continuous_subtype_val
  have ht : DiscreteTopology Gal(E/ℚ) := by infer_instance
  exact (isOpen_discrete ({1} : Set Gal(E/ℚ))).preimage hc

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.quotient_onto
#print axioms Erdos137.PrimeSplit.quotient_open
