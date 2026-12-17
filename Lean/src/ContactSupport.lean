import ContactTotal

namespace Erdos137.Relative
open Erdos364 Erdos364.CoverField NumberField Real Finset Module
open OAI.NumberTheory.Beal.Weighted OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable (E : Type) [Field E] [NumberField E] (n : ℕ)

def baseSupport := (represented E n).image place

variable {E n} {S : Finset (FinPlace E)}

theorem extra_null {v : FinPlace E} (hv : v ∉ baseSupport E n) :
    scaleW n v.resPrime = 0 ∧ scaleC n v.resPrime = 0 ∧ scaleD n v.resPrime = 0 ∧
    Mixed.contact v.resPrime.val = 0 := by
  have hp : v.resPrime.val ∉ Mixed.support n := fun h =>
    hv (mem_image.mpr ⟨v.mathlib,mem_biUnion.mpr ⟨_,h,mathlib_above v⟩,
      FinitePlace.equivHeightOneSpectrum.apply_symm_apply v⟩)
  simp only [Mixed.support,mem_insert,mem_union,not_or] at hp
  have hm : n.factorization v.resPrime.val = 0 := Finsupp.notMem_support_iff.mp hp.2.2.1
  simp [scaleC,scaleD,scaleW,Mixed.proximity,Mixed.contact,Mixed.weakJet,Mixed.jet,
    Mixed.weight,hm,hp.1,hp.2.1]

def atPivot (n : ℕ) (v : FinPlace E) :=
  pivotVolume (scaleC n v.resPrime) (scaleD n v.resPrime) (scaleW n v.resPrime)

theorem extended_pivot (hS : baseSupport E n ⊆ S) :
    ∑ v ∈ S, v.place.weight * atPivot n v = pivotSum E n := by
  rw [← sum_subset hS (f:=fun v => v.place.weight * atPivot n v)]
  · rw [baseSupport,sum_image]
    · rfl
    · exact FinitePlace.equivHeightOneSpectrum.injective.injOn
  · intro v _ hv
    obtain ⟨hw,hc,hd,_⟩ := extra_null hv
    simp [atPivot,hw,hc,hd,pivotVolume,Mixed.orderOne,Mixed.orderTwo]

theorem extended_cut (hS : baseSupport E n ⊆ S) :
    ∑ v ∈ S, v.place.weight * Mixed.contact v.resPrime.val = contactSum E n := by
  rw [← sum_subset hS (f:=fun v => v.place.weight * Mixed.contact v.resPrime.val)]
  · rw [baseSupport,sum_image]
    · rfl
    · exact FinitePlace.equivHeightOneSpectrum.injective.injOn
  · intro v _ hv
    rw [(extra_null hv).2.2.2,mul_zero]

variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (n : ℕ)

def deltaMass := ((OAI.NumberTheory.ABC.logRootDiscriminant E - log 12/2)/2) *
  (∫ t : ℝ, Mixed.profile t ^ 2)

theorem finite_support (hF : finrank ℚ F = 2) (extra : Finset (FinPlace E)) :
    ∃ T : Finset (FinPlace E), extra ⊆ T ∧ baseSupport E n ⊆ T ∧
      ∀ S : Finset (FinPlace E), T ⊆ S →
        (∑ v ∈ S, v.place.weight * (deltaLocal F E v.resPrime *
          (∫ t : ℝ, Mixed.profile t ^ 2))) = finrank F E * deltaMass E := by
  have hd := delta_total F E hF
  refine ⟨extra ∪ baseSupport E n ∪ hd.finite.toFinset,?_,?_,?_⟩
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right.trans subset_union_left
  intro S hs
  have hz : ∀ v ∉ S, deltaLocal F E v.resPrime = 0 := by
    intro v hv
    by_contra hh
    exact hv (hs (mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hh)))
  simp_rw [← mul_assoc]
  rw [← sum_mul,← hd.eq_sum S hz,deltaMass,mul_assoc]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.finite_support
#print axioms Erdos137.Relative.extended_pivot
#print axioms Erdos137.Relative.extended_cut
