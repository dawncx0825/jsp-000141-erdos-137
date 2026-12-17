import PriceSlots
import OAI.NumberTheory.Beal.Jets.PrismConstruction

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Relative
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.Weighted OAI.NumberTheory.ABC
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] (v : FinPlace E)

theorem discr_bound (P : Prism v.resPrime E) (s : ℕ) :
    -log (v.abv (discr E)) ≤ ∑ h, ∑ g, exactFee v P s 0 g h := by
  let r := LinearOrder.lift' (Fintype.equivFin (E →+* ℂ_[v.resPrime])) (Fintype.equivFin _).injective
  let f (σ τ : E →+* ℂ_[v.resPrime]) := log ‖P.ev (s,σ) (P.eta (s,τ))‖
  have he (σ : E →+* ℂ_[v.resPrime]) : (∑ τ, f σ τ) =
      (∑ τ with τ < σ, f σ τ) + ∑ τ with σ < τ, f σ τ := by
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun τ _ => ?_
    rcases lt_trichotomy τ σ with ht|rfl|ht
    · simp [ht,not_lt.mpr ht.le]
    · have hz : P.ev (s,τ) (P.eta (s,τ)) = 0 := (P.ker _ _).mpr (dvd_refl _)
      simp [f,hz]
    · simp [ht,not_lt.mpr ht.le]
  have h1 : 2 * (∑ σ, ∑ τ with τ < σ, f σ τ) ≤ log (v.abv (discr E)) := by
    rw [← discr_norm]; exact P.contact_discr s
  have h2 : 2 * (∑ σ, ∑ τ with σ < τ, f σ τ) ≤ log (v.abv (discr E)) := by
    rw [← discr_norm]; exact @Prism.contact_discr _ _ _ _ P (@OrderDual.instLinearOrder _ r) s
  have hh : (∑ σ, ∑ τ, f σ τ) ≤ log (v.abv (discr E)) := by
    simp_rw [he,sum_add_distrib]
    linarith
  refine (neg_le_neg hh).trans_eq ?_
  rw [← Equiv.sum_comp (slotEquiv v),← sum_neg_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp (slotEquiv v),← sum_neg_distrib]
  rfl

theorem same_weighted (w : 𝓞 E) (g : Gal(E/ℚ)) (f : Gal(E/ℚ) → ℝ) :
    ∑ h, sigmaFee v w g h * f h =
      ∑ σ : inertia v.asIdeal, ((depth v.asIdeal (σ.val • w - w):ℝ) * log v.resPrime.val / v.e)
        * f (σ.val*g) := by
  simp only [sigmaFee,ite_mul,zero_mul,← sum_filter]
  symm
  apply sum_bij (fun σ _ => σ.val*g)
  · intro σ _
    rw [mem_filter,mul_inv_cancel_right]
    exact ⟨mem_univ _,σ.property⟩
  · intro σ _ τ _ he
    exact Subtype.ext (mul_right_cancel he)
  · intro h hh
    exact ⟨⟨_,(mem_filter.mp hh).2⟩,mem_univ _,inv_mul_cancel_right _ _⟩
  · intro σ _
    simp

omit [IsGalois ℚ E] in
theorem total_unique_le {f g : FinPlace E → ℝ} {a : ℝ} (hf : Total f a) (hg : Total g a)
    (hle : ∀ w, f w ≤ g w) : f v = g v := by
  let s := insert v (hf.finite.toFinset ∪ hg.finite.toFinset)
  have hs : a = ∑ w ∈ s, w.place.weight * f w := hf.eq_sum s (by
    intro w hw
    exact not_ne_iff.mp fun h => hw (mem_insert_of_mem (mem_union_left _ (hf.finite.mem_toFinset.mpr h))))
  have ht : a = ∑ w ∈ s, w.place.weight * g w := hg.eq_sum s (by
    intro w hw
    exact not_ne_iff.mp fun h => hw (mem_insert_of_mem (mem_union_right _ (hg.finite.mem_toFinset.mpr h))))
  exact mul_left_cancel₀ v.place.weight_pos.ne'
    ((sum_eq_sum_iff_of_le fun w _ => mul_le_mul_of_nonneg_left (hle w) w.place.weight_pos.le).mp
      (hs.symm.trans ht) v (mem_insert_self ..))

end
end Erdos137.Price
#print axioms Erdos137.Price.discr_bound
