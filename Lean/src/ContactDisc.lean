import ContactLift

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois ℚ E]
  {P : Prism p F} {Q : Prism p E} {φ : F →+* ℂ_[p]}
  (A : Along (algebraMap F E) P Q) (W : ∀ t : E →+* E, Nonempty (Along t Q Q))
  {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2) (m : ℕ)

def deltaLocal (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (p : Nat.Primes) :=
  ((finrank F E:ℝ)*log ‖(12:ℂ_[p])‖ - log ‖(discr E:ℂ_[p])‖) / 4


include A W hr hF in
theorem forwardCut (φ : F →+* ℂ_[p]) [ord : LinearOrder (fiber (algebraMap F E) φ)] :
    deltaLocal F E p ≤ ∑ σ : fiber (algebraMap F E) φ, liftCut Q m σ (univ.filter (· < σ)) := by
  have h := fiber_log A W hr hF m φ
  simp only [liftCut,Scalar.price,Finset.sum_neg_distrib,deltaLocal]
  linarith

include A W hr hF in
theorem fullCut (φ : F →+* ℂ_[p]) [ord : LinearOrder (fiber (algebraMap F E) φ)] :
    2 * deltaLocal F E p ≤ ∑ σ : fiber (algebraMap F E) φ, liftCut Q m σ (univ.erase σ) := by
  have hf := forwardCut A W hr hF m φ
  have hb : deltaLocal F E p ≤ ∑ σ : fiber (algebraMap F E) φ, liftCut Q m σ (univ.filter (σ < ·)) :=
    forwardCut (ord:=@OrderDual.instLinearOrder _ ord) A W hr hF m φ
  rw [two_mul]
  apply le_trans (add_le_add hf hb)
  rw [← sum_add_distrib]
  apply le_of_eq
  refine sum_congr rfl fun σ _ => ?_
  have he : (univ.filter (· < σ)) ∪ (univ.filter (σ < ·)) = univ.erase σ := by
    ext τ
    simp only [mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true,lt_or_lt_iff_ne]
  have hd : Disjoint (univ.filter (· < σ)) (univ.filter (σ < ·)) := by
    apply disjoint_left.mpr
    intro τ h k
    exact lt_asymm (mem_filter.mp h).2 (mem_filter.mp k).2
  rw [← he,liftCut,liftCut,liftCut,sum_union hd]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.fullCut
