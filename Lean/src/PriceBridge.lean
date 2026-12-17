import PriceBundle
import GeomPairs

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Erdos137.Shift.Pair Erdos137.Relative
open Erdos137.Relative.Joint
open scoped Classical ComplexConjugate BigOperators
noncomputable section

variable {E : Type} [Field E] [NumberField E] (J : Pieces E) {κ a X : ℝ}

theorem entry_label (κ : ℝ) (w v : Fin J.N → ℝ)
    {φ : E →+* ℂ} {c : Gal(E/ℚ)} (hc : ComplexEmbedding.IsConj φ c)
    (i j : Fin J.N) :
    (∑ g, (atLabel J w g i * atLabel J v g j *
       rect sameEnd (J.q κ i) (J.p κ i) (J.q κ j) (J.p κ j) +
       atLabel J w (c*g) i * atLabel J v g j *
       rect oppEnd (J.q κ i) (J.p κ i) (J.q κ j) (J.p κ j))) =
    w i * v j * entry J κ φ i j := by
  rw [sum_eq_single (J.label j)]
  · have he : (∀ x, φ (J.label i x) = conj (φ (J.label j x))) ↔ J.label i = c*J.label j := by
      constructor
      · intro h
        exact AlgEquiv.ext fun x => φ.injective ((h x).trans (hc.eq (J.label j x)).symm)
      · intro h x
        rw [h,AlgEquiv.mul_apply]
        exact hc.eq _
    simp only [entry,atLabel,he,ite_true,ite_mul,zero_mul,mul_add,mul_ite,mul_zero]
  · intro g _ hg
    simp [atLabel,hg.symm]
  · simp

theorem galArch_bundle (hk : 0 < κ) (hf : Fits J κ a X) (w v : Fin J.N → ℝ)
    {φ : E →+* ℂ} {c : Gal(E/ℚ)} (hc : ComplexEmbedding.IsConj φ c) :
    galArch c a X (bundle J hk w) (bundle J hk v) =
      ∑ i, ∑ j, w i * v j * entry J κ φ i j := by
  unfold galArch
  simp_rw [kernel_bundle J hk hf,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => entry_label J κ w v hc i j

end
end Erdos137.Price
#print axioms Erdos137.Price.galArch_bundle
