import UpTower

namespace Erdos137.Up.StableBase
open NumberField Module Finset
open scoped Classical
noncomputable section
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K] {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i)
  [Field E] [NumberField E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
  [IsGalois F E]

include h in
theorem moved : ∃ g : Gal(E/F), g (algebraMap K E q) ≠ algebraMap K E q := by
  have hc : 1 < Fintype.card Gal(K/F) := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
    exact h.degree_min
  haveI := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨u,hu⟩ := exists_ne (1 : Gal(K/F))
  obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective (F:=F) (K₁:=K) (E:=E) u
  refine ⟨g,fun he => hu (h.distinct ?_)⟩
  change u q = q
  rw [← hg]
  exact (algebraMap K E).injective ((AlgEquiv.restrictNormal_commutes g K q).trans he)

include h in
theorem mark_half (x y : E) (hxy : x ≠ 0 ∨ y ≠ 0) :
    2 * (univ.filter (fun g : Gal(E/F) => x * g.symm (algebraMap K E q) = y)).card ≤
      Fintype.card Gal(E/F) := by
  obtain ⟨g,hg⟩ := h.moved (E:=E)
  let z := algebraMap K E q
  let S := univ.filter (fun t : Gal(E/F) => x * t.symm z = y)
  have hc : S.card ≤ (Sᶜ).card := by
    refine card_le_card_of_injOn (fun t => g⁻¹ * t) ?_ (fun _ _ _ _ he => mul_left_cancel he)
    intro σ hσ
    have hs := (mem_filter.mp hσ).2
    apply mem_compl.mpr
    intro h'
    have ht := (mem_filter.mp h').2
    have hx : x ≠ 0 := by
      intro he
      rw [he,zero_mul] at hs
      exact hxy.elim (fun h => h he) (fun h => h hs.symm)
    exact hg (σ.symm.injective (mul_left_cancel₀ hx (ht.trans hs.symm)))
  rw [card_compl] at hc
  change 2 * S.card ≤ _
  omega

end
end Erdos137.Up.StableBase
#print axioms Erdos137.Up.StableBase.moved
#print axioms Erdos137.Up.StableBase.mark_half
