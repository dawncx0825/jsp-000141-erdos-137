import GeomUniform

namespace Erdos137.Relative
open NumberField Finset
open scoped Classical
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem selected_iff (g : Gal(E/ℚ)) :
    selected F g ↔ ∃ τ : Gal(E/F), τ.restrictScalars ℚ = g := by
  constructor
  · intro h
    exact ⟨AlgEquiv.ofRingEquiv (f:=g.toRingEquiv) h,AlgEquiv.ext (fun _ => rfl)⟩
  · rintro ⟨τ,rfl⟩ x
    exact τ.commutes x

def baseIndex (ρ : Gal(E/ℚ)) (s : Gal(E/F) × Bool) :=
  if s.2 then s.1.restrictScalars ℚ else s.1.restrictScalars ℚ * ρ

theorem baseIndex_selected {ρ : Gal(E/ℚ)} (hρ : ¬ selected F ρ) (s : Gal(E/F) × Bool) :
    selected F (baseIndex ρ s) ↔ s.2 = true := by
  unfold baseIndex
  split
  · rename_i h
    exact iff_of_true ((selected_iff _).mpr ⟨_,rfl⟩) h
  · rename_i h
    refine iff_of_false (fun hs => hρ ?_) h
    intro x
    apply s.1.injective
    exact (hs x).trans (s.1.commutes x).symm

theorem baseIndex_injective {ρ : Gal(E/ℚ)} (hρ : ¬ selected F ρ) :
    Function.Injective (baseIndex (F:=F) ρ) := by
  rintro ⟨σ,a⟩ ⟨τ,b⟩ he
  have h : a = true ↔ b = true := by
    have h1 := baseIndex_selected hρ (σ,a)
    rw [he] at h1
    exact h1.symm.trans (baseIndex_selected hρ (τ,b))
  have hab : a=b := by cases a <;> cases b <;> simp_all
  subst b
  suffices σ=τ by rw [this]
  apply AlgEquiv.restrictScalars_injective ℚ
  cases a
  · exact mul_right_cancel (show σ.restrictScalars ℚ * ρ = τ.restrictScalars ℚ * ρ from he)
  · exact he

/-- The orientation of a conjugate pair can be chosen downstairs in
the selected automorphism group. Both components are acted on by left
multiplication, so no edge switches components. -/
theorem baseIndex_conj (ρ : Gal(E/ℚ)) (c : Gal(E/F)) (s : Gal(E/F) × Bool) :
    c.restrictScalars ℚ * baseIndex ρ s = baseIndex ρ (c*s.1,s.2) := by
  simp only [baseIndex]
  split
  · rfl
  · rw [← mul_assoc];rfl

variable [IsGalois ℚ E] [IsGalois F E]

theorem two_copies (hF : Module.finrank ℚ F = 2) :
    Fintype.card (Gal(E/F) × Bool) = Fintype.card Gal(E/ℚ) := by
  rw [Fintype.card_prod,Fintype.card_bool,mul_comm,selected_count hF,
    ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

theorem other_base (hF : Module.finrank ℚ F = 2) :
    ∃ ρ : Gal(E/ℚ), ¬ selected F ρ := by
  by_contra! h
  have hs : Function.Surjective (AlgEquiv.restrictScalars ℚ : Gal(E/F) → Gal(E/ℚ)) :=
    fun g => (selected_iff g).mp (h g)
  have hc := Fintype.card_le_of_surjective _ hs
  rw [← two_copies hF,Fintype.card_prod,Fintype.card_bool] at hc
  have hp := Fintype.card_pos (α:=Gal(E/F))
  omega

def baseEquiv (hF : Module.finrank ℚ F = 2) :
    Gal(E/F) × Bool ≃ Gal(E/ℚ) :=
  Equiv.ofBijective (baseIndex (other_base (E:=E) hF).choose)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨baseIndex_injective (other_base (E:=E) hF).choose_spec,two_copies hF⟩)

theorem baseEquiv_selected (hF : Module.finrank ℚ F = 2) (s : Gal(E/F) × Bool) :
    selected F (baseEquiv hF s) ↔ s.2 = true :=
  baseIndex_selected (other_base (E:=E) hF).choose_spec s

theorem baseEquiv_true (hF : Module.finrank ℚ F = 2) (τ : Gal(E/F)) :
    baseEquiv hF (τ,true) = τ.restrictScalars ℚ := rfl

theorem baseEquiv_conj [IsTotallyReal F] (hF : Module.finrank ℚ F = 2)
    {φ : E →+* ℂ} {c : Gal(E/ℚ)} (hc : ComplexEmbedding.IsConj φ c)
    (s : Gal(E/F) × Bool) :
    c * baseEquiv hF s =
      baseEquiv hF ((selected_conjugation F φ).exists.choose*s.1,s.2) := by
  let c' := (selected_conjugation F φ).exists.choose
  have h : ComplexEmbedding.IsConj φ (c'.restrictScalars ℚ) :=
    (selected_conjugation F φ).exists.choose_spec
  rw [hc.ext h]
  exact baseIndex_conj _ _ _

end
end Erdos137.Relative
#print axioms Erdos137.Relative.baseEquiv_selected
#print axioms Erdos137.Relative.baseEquiv_conj
