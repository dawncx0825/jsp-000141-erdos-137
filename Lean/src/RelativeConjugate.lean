import RelativeFiber

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open NumberField Module Finset Real OAI.NumberTheory.Beal.Jets

variable {p : Nat.Primes} {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
  {P : Prism p F} {Q : Prism p E} {m : ℕ}

lemma eval_le {x y : Q.R} (h : x ∣ y) (σ : E →+* ℂ_[p]) :
    ‖Q.ev (m,σ) y‖ ≤ ‖Q.ev (m,σ) x‖ := by
  obtain ⟨z,rfl⟩ := h
  rw [map_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Q.norm_ev_le_one ..)

lemma eval_eq {x y : Q.R} (h : Associated x y) (σ : E →+* ℂ_[p]) :
    ‖Q.ev (m,σ) x‖ = ‖Q.ev (m,σ) y‖ :=
  le_antisymm (eval_le h.symm.dvd σ) (eval_le h.dvd σ)

lemma Along.comp_contact {t : E →+* E} (B : Along t Q Q) (m : ℕ) (σ τ : E →+* ℂ_[p]) :
    ‖Q.ev (m,σ.comp t) (Q.eta (m,τ.comp t))‖ ≤ ‖Q.ev (m,σ) (Q.eta (m,τ))‖ := by
  have h : Q.eta (m,τ) ∣ B.map (Q.eta (m,τ.comp t)) := by
    rw [← Q.ker,B.ev,Q.ker]
  rw [← B.ev]
  exact eval_le h σ

theorem equiv_contact (B : ∀ t : E →+* E, Nonempty (Along t Q Q)) (m : ℕ)
    (t : E ≃+* E) (σ τ : E →+* ℂ_[p]) :
    ‖Q.ev (m,σ.comp t.toRingHom) (Q.eta (m,τ.comp t.toRingHom))‖ =
      ‖Q.ev (m,σ) (Q.eta (m,τ))‖ := by
  refine le_antisymm ((B t.toRingHom).some.comp_contact m σ τ) ?_
  have h (σ : E →+* ℂ_[p]) : (σ.comp t.toRingHom).comp t.symm.toRingHom = σ :=
    RingHom.ext (fun x => congrArg σ (t.apply_symm_apply x))
  have ht := (B t.symm.toRingHom).some.comp_contact m
    (σ.comp t.toRingHom) (τ.comp t.toRingHom)
  rwa [h,h] at ht

theorem opposite_contact {i : F →+* E} (A : Along i P Q)
    {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2)
    {φ ψ : F →+* ℂ_[p]} (hne : φ ≠ ψ) (hpair : ∀ σ, σ = φ ∨ σ = ψ)
    (m : ℕ) {σ : E →+* ℂ_[p]} (hσ : σ.comp i = ψ) :
    (∑ τ ∈ fiber i φ, log ‖Q.ev (m,σ) (Q.eta (m,τ))‖) =
      log ‖2*ψ r‖ := by
  have hu (τ) (hτ : τ ∈ fiber i φ) :
      ‖Q.ev (m,σ) (Q.eta (m,τ))‖ ≠ 0 := by
    intro h
    have e := Q.ev_eta_ne (i:=(m,σ)) (j:=(m,τ))
    have hs : σ = τ := congrArg Prod.snd (of_not_not (fun h' => e h' (norm_eq_zero.mp h)))
    subst τ
    exact hne ((mem_fiber.mp hτ).symm.trans hσ)
  rw [← Real.log_prod hu,← norm_prod,← map_prod,
    eval_eq (A.associated_factor hF m φ),A.other m hσ,
    contact P m hr hF hne.symm (fun ρ => (hpair ρ).symm)]

variable [Algebra F E] [FiniteDimensional F E]

lemma above (φ : F →+* ℂ_[p]) :
    ∃ σ : E →+* ℂ_[p], σ.comp (algebraMap F E) = φ := by
  have h : 0 < (fiber (algebraMap F E) φ).card := by rw [fiber_card]; exact finrank_pos
  obtain ⟨σ,hσ⟩ := Finset.card_pos.mp h
  exact ⟨σ,mem_fiber.mp hσ⟩

theorem conjugate [IsGalois ℚ E] {φ ψ : F →+* ℂ_[p]} (hne : φ ≠ ψ)
    (hpair : ∀ σ, σ = φ ∨ σ = ψ) :
    ∃ t : E ≃+* E, ∀ σ ∈ fiber (algebraMap F E) φ,
      (σ.comp t.toRingHom).comp (algebraMap F E) = ψ := by
  obtain ⟨σ,hσ⟩ := above (E:=E) φ
  obtain ⟨τ,hτ⟩ := above (E:=E) ψ
  let := σ.toAlgebra
  let e : (E →+* ℂ_[p]) ≃ Gal(E/ℚ) :=
    (RingHom.equivRatAlgHom E ℂ_[p]).trans (Normal.algHomEquivAut ℚ ℂ_[p] E)
  let t := (e τ).toRingEquiv
  have hc : σ.comp t.toRingHom = τ := by
    apply RingHom.ext
    intro x
    exact RingHom.congr_fun (e.symm_apply_apply τ) x
  refine ⟨t,?_⟩
  intro ρ hρ
  refine (hpair _).resolve_left fun he => hne ?_
  rw [← hσ,← hτ,← hc]
  apply RingHom.ext
  intro x
  exact congrArg σ (ρ.injective (RingHom.congr_fun ((mem_fiber.mp hρ).trans he.symm) x))

end Erdos364.Relative
