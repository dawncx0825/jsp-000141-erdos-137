import RelativeClear

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open NumberField Module Finset OAI.NumberTheory.Beal.Jets

variable {p : Nat.Primes} {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
  {P : Prism p F} {Q : Prism p E} {i : F →+* E} {φ ψ : F →+* ℂ_[p]} {m : ℕ}

omit [NumberField F] in
open scoped Classical in
def fiber (i : F →+* E) (φ : F →+* ℂ_[p]) : Finset (E →+* ℂ_[p]) :=
  univ.filter (fun σ => σ.comp i = φ)

omit [NumberField F] in
@[simp] theorem mem_fiber {σ : E →+* ℂ_[p]} :
    σ ∈ fiber i φ ↔ σ.comp i = φ := by
  classical
  simp [fiber]

lemma fiber_card [Algebra F E] [FiniteDimensional F E] (φ : F →+* ℂ_[p]) :
    (fiber (algebraMap F E) φ).card = finrank F E := by
  let := φ.toAlgebra
  let e : (fiber (algebraMap F E) φ) ≃ (E →ₐ[F] ℂ_[p]) := {
    toFun σ := {σ.val with
      commutes' := fun r => RingHom.congr_fun (mem_fiber.mp σ.property) r }
    invFun σ := ⟨σ.toRingHom,mem_fiber.mpr (RingHom.ext fun r => σ.commutes r)⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, AlgHom.card]

theorem product_dvd {s : Finset (E →+* ℂ_[p])} {x : Q.R}
    (hx : ∀ σ ∈ s, Q.ev (m,σ) x = 0) :
    (∏ σ ∈ s, Q.eta (m,σ)) ∣ x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert σ s hs ih =>
    obtain ⟨y,rfl⟩ := (Q.ker ..).mp (hx σ (mem_insert_self ..))
    rw [prod_insert hs]
    refine mul_dvd_mul_left _ (ih ?_)
    intro τ hτ
    have ht := hx τ (mem_insert_of_mem hτ)
    rw [map_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (Q.ev_eta_ne fun h =>
      hs (by have ht : τ = σ := congrArg Prod.snd h; rwa [← ht]))

theorem factor_associated {R : Type*} [CommRing R] {a b x y : R}
    (h : a*b = x*y) (hr : x*y ∈ nonZeroDivisors R) (ha : x ∣ a) (hb : y ∣ b) :
    Associated x a := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  have hu : u*v = 1 := (mul_cancel_left_mem_nonZeroDivisors hr).mp (by
    calc
      x*y*(u*v) = x*u*(y*v) := by ring
      _ = x*y := h
      _ = x*y*1 := by rw [mul_one])
  exact ⟨⟨u,v,hu,(mul_comm v u).trans hu⟩,rfl⟩

theorem Along.associated_factor (A : Along i P Q) (hF : finrank ℚ F = 2)
    (m : ℕ) (φ : F →+* ℂ_[p]) :
    Associated (∏ σ ∈ fiber i φ, Q.eta (m,σ)) (A.factor m φ) := by
  classical
  obtain ⟨ψ,hne,hpair⟩ := partner hF φ
  let t := (univ : Finset (E →+* ℂ_[p])).filter fun σ => σ.comp i ≠ φ
  have hx : (∏ σ ∈ fiber i φ, Q.eta (m,σ)) * (∏ σ ∈ t, Q.eta (m,σ)) = Q.xi m := by
    rw [Q.xi_eq_prod]
    exact prod_filter_mul_prod_filter_not _ (fun σ : E →+* ℂ_[p] => σ.comp i = φ) _
  refine factor_associated ((A.split m hne hpair).symm.trans hx.symm)
    (hx.symm ▸ Q.xi_regular m) (product_dvd ?_) (product_dvd ?_)
  · intro σ hσ
    exact A.zero m (mem_fiber.mp hσ)
  · intro σ hσ
    exact A.zero m ((hpair _).resolve_left (mem_filter.mp hσ).2)

end Erdos364.Relative
