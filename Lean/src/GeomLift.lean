import GeomAverage

namespace Erdos137.Relative
open NumberField Finset
open scoped Classical
noncomputable section

section groups

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
  (π : G →* H) (hπ : Function.Surjective π)
include hπ

omit [Fintype H] in
private theorem fibre_uniform (x y : H) :
    (univ.filter (fun g => π g = x)).card = (univ.filter (fun g => π g = y)).card := by
  obtain ⟨a,ha⟩ := hπ (y*x⁻¹)
  apply card_bij' (fun g _ => a*g) (fun g _ => a⁻¹*g)
  · intro g hg
    exact mem_filter.mpr ⟨mem_univ _,by rw [map_mul,ha,(mem_filter.mp hg).2,inv_mul_cancel_right]⟩
  · intro g hg
    exact mem_filter.mpr ⟨mem_univ _,by rw [map_mul,map_inv,ha,(mem_filter.mp hg).2,
      mul_inv_rev,inv_inv,inv_mul_cancel_right]⟩
  · exact fun g _ => inv_mul_cancel_left _ _
  · exact fun g _ => mul_inv_cancel_left _ _

private theorem fibre_card (t : ℕ) (ht : Fintype.card G = Fintype.card H*t) (x : H) :
    (univ.filter (fun g => π g = x)).card = t := by
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α:=H))
  rw [← ht,← card_univ,← card_univ]
  have hs : (↑(univ : Finset G) : Set G).MapsTo π (univ : Finset H) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hs]
  exact (sum_const_nat fun y _ => fibre_uniform π hπ y x).symm

end groups

variable {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field L] [NumberField L] [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  [IsGalois F E] [IsGalois F L]

theorem lifts_card (τ : Gal(E/F)) :
    (univ.filter (fun g : Gal(L/F) => AlgEquiv.restrictNormalHom E g = τ)).card =
      Module.finrank E L := by
  apply fibre_card _ (AlgEquiv.restrictNormalHom_surjective L)
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,Module.finrank_mul_finrank]

/-- Pullback of an arbitrary selected charge, including marked masses. -/
theorem lifted_sum (f : Gal(E/F) → ℝ) :
    (∑ g : Gal(L/F), f (AlgEquiv.restrictNormalHom E g)) =
      (Module.finrank E L:ℝ) * ∑ τ : Gal(E/F), f τ := by
  rw [← sum_fiberwise' univ (AlgEquiv.restrictNormalHom E) f,mul_sum]
  exact sum_congr rfl fun τ _ => by rw [sum_const,lifts_card,nsmul_eq_mul]

omit [NumberField F] [NumberField E] [NumberField L] [IsGalois F L] in
/-- The point marked by a lift has exactly the same evaluation downstairs. -/
theorem lifted_mark (g : Gal(L/F)) (x : E) :
    g.symm (algebraMap E L x) = algebraMap E L ((AlgEquiv.restrictNormalHom E g).symm x) := by
  change g.symm (algebraMap E L x) = algebraMap E L (((AlgEquiv.restrictNormalHom E g)⁻¹) x)
  rw [← map_inv]
  exact (g.symm.restrictNormal_commutes E x).symm

omit [NumberField F] [NumberField E] [NumberField L] [IsGalois F L] in
theorem lifted_conjugation (φ : L →+* ℂ) (c : Gal(L/F))
    (hc : ComplexEmbedding.IsConj φ c) :
    ComplexEmbedding.IsConj (φ.comp (algebraMap E L)) (AlgEquiv.restrictNormalHom E c) := by
  apply RingHom.ext
  intro x
  change star (φ (algebraMap E L x)) = φ (algebraMap E L (c.restrictNormal E x))
  rw [AlgEquiv.restrictNormal_commutes,hc.eq]

theorem lifted_edges [IsTotallyReal F] [IsTotallyComplex E] [IsTotallyComplex L]
    (hF : Module.finrank ℚ F = 2) :
    edgeVolume F L = (Module.finrank E L:ℝ) * edgeVolume F E := by
  rw [edge_volume hF,edge_volume hF,← Module.finrank_mul_finrank F E L]
  push_cast
  ring

end
end Erdos137.Relative
#print axioms Erdos137.Relative.lifted_sum
#print axioms Erdos137.Relative.lifted_mark
#print axioms Erdos137.Relative.lifted_conjugation
#print axioms Erdos137.Relative.lifted_edges
