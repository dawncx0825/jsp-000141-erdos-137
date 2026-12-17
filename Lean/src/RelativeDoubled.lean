import RelativeConjugate
import Mathlib.Data.Sum.Order

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open NumberField Module Finset Real OAI.NumberTheory.Beal.Jets

theorem double_index {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α]
    (e : α ⊕ α ≃ β) (f : β → β → ℝ) (D d : ℝ)
    (hall : ∀ [LinearOrder β], 2 * (∑ i, ∑ j with j < i, f i j) ≤ D)
    (hsame : ∀ i j, f (e (.inr i)) (e (.inr j)) = f (e (.inl i)) (e (.inl j)))
    (hcross : ∀ i, ∑ j, f (e (.inr i)) (e (.inl j)) = d) :
    4 * (∑ i, ∑ j with j < i, f (e (.inl i)) (e (.inl j))) +
      2 * Fintype.card α * d ≤ D := by
  let : LinearOrder β := LinearOrder.lift' (fun x => toLex (e.symm x))
    (toLex.injective.comp e.symm.injective)
  have hh : 2 * (∑ i, ∑ j with j < i, f i j) ≤ D := hall
  have ho (i j) : e i < e j ↔ toLex i < toLex j := by
    change toLex (e.symm (e i)) < toLex (e.symm (e j)) ↔ _
    rw [e.symm_apply_apply,e.symm_apply_apply]
  have hleft (i : α) : (∑ j with j < e (.inl i), f (e (.inl i)) j) =
      ∑ j with j < i, f (e (.inl i)) (e (.inl j)) := by
    rw [sum_filter,← e.sum_comp,Fintype.sum_sum_type]
    simp [ho,sum_filter]
  have hright (i : α) : (∑ j with j < e (.inr i), f (e (.inr i)) j) =
      d + ∑ j with j < i, f (e (.inl i)) (e (.inl j)) := by
    rw [sum_filter,← e.sum_comp,Fintype.sum_sum_type]
    simp [ho,sum_filter,hsame,hcross]
  rw [← e.sum_comp,Fintype.sum_sum_type] at hh
  simp only [hleft,hright,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hh
  linarith only [hh]

variable {p : Nat.Primes} {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [FiniteDimensional F E] {φ ψ : F →+* ℂ_[p]} {Q : Prism p E} {P : Prism p F}

theorem pair_equiv (hne : φ ≠ ψ) (hF : finrank ℚ F = 2)
    {t : E ≃+* E} (ht : ∀ σ ∈ fiber (algebraMap F E) φ,
      (σ.comp t.toRingHom).comp (algebraMap F E) = ψ) :
    ∃ e : (fiber (algebraMap F E) φ) ⊕ (fiber (algebraMap F E) φ) ≃ (E →+* ℂ_[p]),
      (∀ x, e (.inl x) = x.val) ∧ (∀ x, e (.inr x) = x.val.comp t.toRingHom) := by
  let S := fiber (algebraMap F E) φ
  let f : S ⊕ S → (E →+* ℂ_[p]) := Sum.elim (fun x => x.val) (fun x => x.val.comp t.toRingHom)
  have sep (x y : S) : x.val ≠ y.val.comp t.toRingHom := by
    intro hxy
    exact hne ((mem_fiber.mp x.property).symm.trans
      ((congrArg (fun z : E →+* ℂ_[p] => z.comp (algebraMap F E)) hxy).trans
        (ht y y.property)))
  have hi : Function.Injective f := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (sep x y h)
    · exact False.elim (sep y x h.symm)
    · apply congrArg Sum.inr
      apply Subtype.ext
      apply RingHom.ext
      intro z
      obtain ⟨u,rfl⟩ := t.surjective z
      exact RingHom.congr_fun h u
  have hc : Fintype.card (S ⊕ S) = Fintype.card (E →+* ℂ_[p]) := by
    have he := finrank_mul_finrank ℚ F E
    rw [hF,two_mul] at he
    rw [Fintype.card_sum,Fintype.card_coe,Embeddings.card]
    exact (congrArg (fun x => x+x) (fiber_card (E:=E) φ)).trans he
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩),
    fun _ => rfl,fun _ => rfl⟩

/-- The relative discriminant obtained by removing the cross terms between
the two fibers from the absolute contact bound. -/
theorem fiber_log [IsGalois ℚ E] (A : Along (algebraMap F E) P Q)
    (B : ∀ t : E →+* E, Nonempty (Along t Q Q))
    {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2) (m : ℕ) (φ : F →+* ℂ_[p])
    [LinearOrder (fiber (algebraMap F E) φ)] :
    4 * (∑ σ : fiber (algebraMap F E) φ, ∑ τ with τ < σ,
      log ‖Q.ev (m,σ.val) (Q.eta (m,τ.val))‖) +
    finrank F E * log ‖(12 : ℂ_[p])‖ ≤ log ‖(discr E : ℂ_[p])‖ := by
  obtain ⟨ψ,hne,hpair⟩ := partner hF φ
  obtain ⟨t,ht⟩ := conjugate (E:=E) hne hpair
  obtain ⟨e,hleft,hright⟩ := pair_equiv hne hF ht
  have hb := double_index e (fun σ τ => log ‖Q.ev (m,σ) (Q.eta (m,τ))‖)
    (log ‖(discr E : ℂ_[p])‖) (log ‖2*ψ r‖) (Q.contact_discr m)
    (fun i j => by rw [hright,hright,hleft,hleft,equiv_contact B])
    (fun i => by
      simp only [hright,hleft]
      rw [Finset.sum_coe_sort _ (fun τ => log ‖Q.ev (m,i.val.comp t.toRingHom) (Q.eta (m,τ))‖)]
      exact opposite_contact A hr hF hne hpair m (ht i i.property))
  have hd : ‖(12 : ℂ_[p])‖ = ‖2*ψ r‖^2 := by
    rw [← norm_pow,mul_pow,root_map hr]; norm_num
  simp only [hleft,Fintype.card_coe,fiber_card] at hb
  rw [hd,log_pow,Nat.cast_ofNat,mul_left_comm (finrank F E : ℝ),← mul_assoc]
  exact hb

end Erdos364.Relative
