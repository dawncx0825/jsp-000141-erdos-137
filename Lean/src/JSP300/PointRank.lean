import JSP300.PointRows
import JSP300.CoverFieldPointGalois

namespace Erdos364.CoverField
open NumberField IntermediateField
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {r q : K}

theorem moves_generator [IsGalois (base r) (point r q)]
    (hk : 2 ≤ Module.finrank (base r) (point r q)) :
    ∃ τ : Gal((point r q)/(base r)), τ (generator r q) ≠ generator r q := by
  by_contra! h
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (generator r q)).mpr h
  have hh : algebraMap (base r) K a = q :=
    congrArg (algebraMap (point r q) K) ha
  have hq : q ∈ (⊥ : IntermediateField (base r) K) := IntermediateField.mem_bot.mpr ⟨a,hh⟩
  have h1 : Module.finrank (base r) (point r q) = 1 :=
    finrank_adjoin_simple_eq_one_iff.mpr hq
  omega

theorem rank_row [IsGalois (base r) (point r q)]
    (hk : 2 ≤ Module.finrank (base r) (point r q))
    {a : point r q} (ha : a ≠ 0) :
    ∃ τ : Gal((point r q)/(base r)),
      a*τ (a*generator r q) ≠ a*generator r q*τ a := by
  obtain ⟨τ,hτ⟩ := moves_generator hk
  refine ⟨τ,?_⟩
  rw [map_mul,← mul_assoc,mul_right_comm a (generator r q)]
  exact fun h => hτ (mul_left_cancel₀ (mul_ne_zero ha ((map_ne_zero τ).mpr ha)) h)

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [Algebra F ℂ]

def complexSlots (σ : E →ₐ[F] ℂ) : Gal(E/F) ≃ (E →ₐ[F] ℂ) := by
  let f : Gal(E/F) → (E →ₐ[F] ℂ) := fun τ => σ.comp τ.toAlgHom
  have hi : Function.Injective f := fun τ υ h =>
    AlgEquiv.ext fun x => σ.injective (DFunLike.congr_fun h x)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,?_⟩)
  rw [AlgHom.card,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

theorem complexSlots_apply (σ : E →ₐ[F] ℂ) (τ : Gal(E/F)) (x : E) :
    complexSlots σ τ x = σ (τ x) := rfl

end
end Erdos364.CoverField
