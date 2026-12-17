import RelativeClearing

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open NumberField Module Real OAI.NumberTheory.Beal.Jets

variable {p : Nat.Primes} {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  {P : Prism p F} {Q : Prism p E} (σ₀ : E →+* ℂ_[p])

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
def restrictionSlot (t : Gal(E/F)) :
    fiber (algebraMap F E) (σ₀.comp (algebraMap F E)) :=
  ⟨σ₀.comp t.symm.toRingEquiv.toRingHom,mem_fiber.mpr
    (RingHom.ext (fun x => congrArg σ₀ (t.symm.commutes x)))⟩

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem slot_apply (t : Gal(E/F)) (x : E) :
    (restrictionSlot σ₀ t).val x = σ₀ (t.symm x) := rfl

omit [NumberField F] [FiniteDimensional F E] [IsGalois F E] in
theorem slot_inj : Function.Injective (restrictionSlot (F:=F) σ₀) := by
  intro s t he
  have hh : s.symm = t.symm := by
    apply AlgEquiv.ext
    intro x
    exact σ₀.injective (congrArg (fun σ => σ.val x) he)
  exact congrArg AlgEquiv.symm hh

def slots : Gal(E/F) ≃ fiber (algebraMap F E) (σ₀.comp (algebraMap F E)) := by
  refine Equiv.ofBijective (restrictionSlot σ₀)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨slot_inj σ₀,?_⟩)
  rw [Fintype.card_coe,fiber_card,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

def lifted (x : 𝓞 E) (σ : fiber (algebraMap F E) (σ₀.comp (algebraMap F E))) : 𝓞 E :=
  RingOfIntegers.mapRingHom (((slots σ₀).symm σ).toRingEquiv.toRingHom) x

theorem lifted_eval (x : 𝓞 E) (σ : fiber (algebraMap F E) (σ₀.comp (algebraMap F E))) :
    σ.val (lifted σ₀ x σ) = σ₀ x := by
  obtain ⟨t,rfl⟩ := (slots σ₀).surjective σ
  rw [lifted,Equiv.symm_apply_apply,RingOfIntegers.mapRingHom_apply]
  exact congrArg σ₀ (t.symm_apply_apply x)

theorem Along.row (A : Along (algebraMap F E) P Q) {r : 𝓞 F}
    (hr : r^2 = 3) (hF : finrank ℚ F = 2) (m : ℕ)
    (u v : 𝓞 E) (hu : σ₀ u ≠ 0) {c d : ℝ} (hc : 0 ≤ c)
    (hx : ‖σ₀ v / σ₀ u‖ ≤ exp (-c))
    (hd : ∀ J : Jet ℂ_[p] ℂ_[p], J.Good ((σ₀.comp (algebraMap F E)) r) →
      ‖J.D (σ₀ v / σ₀ u)‖ ≤ exp (-d)) :
    let φ := σ₀.comp (algebraMap F E)
    Nonempty (Cleared Q m (A.factor m φ) (-log ‖σ₀ u‖) c d (fiber (algebraMap F E) φ)
      (lifted σ₀ u) (lifted σ₀ v)) := by
  intro φ
  have hu' : ‖σ₀ u‖ ≤ 1 := by
    rw [← Q.ev_of (m,σ₀) u]
    exact Q.norm_ev_le_one _ _
  exact A.clearing hr hF m φ _ _ hu hu' rfl hx hc hd (lifted_eval σ₀ u)
    (fun σ => (lifted_eval σ₀ v σ).trans (mul_div_cancel₀ _ hu).symm)

end Erdos364.Relative
