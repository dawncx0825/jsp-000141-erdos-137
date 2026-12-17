import ContactPrices
import ContactMinor
import ContactCross

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois ℚ E]
  {P : Prism p F} {Q : Prism p E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x u b : ℝ} {B : ShiftedJet P (m,φ) c d x}
  {A : Along (algebraMap F E) P Q}
  (W : ∀ t : E →+* E, Nonempty (Along t Q Q))
  {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2)
  [LinearOrder (fiber (algebraMap F E) φ)]
  (X : ∀ σ : fiber (algebraMap F E) φ, LayerOne B A σ (beforeCut σ))
  (Y : ∀ σ : fiber (algebraMap F E) φ, LayerTwo B A σ (beforeCut σ))
  (n : ℕ) (C D : fiber (algebraMap F E) φ → ℂ_[p])

def firstMinors :=
  ∑ σ, discounted n B.L (rawFirst X σ) (C σ) (priorProduct Q m σ (beforeCut σ))

def nextMinors :=
  ∑ σ, discounted n B.L (rawSecond Y σ) (D σ)
    (priorProduct Q m σ (beforeCut σ) * priorProduct Q m σ (univ.erase σ))

omit [IsGalois ℚ E] [FiniteDimensional F E] in
theorem firstMinors_eq :
    firstMinors X n C = index n * (firstTotal X - firstCut Q φ m/2) := by
  unfold firstMinors firstTotal firstCut
  rw [sum_div,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have hs : σ ∉ beforeCut σ := by simp [beforeCut]
  rw [rawFirst,discounted_eq _ _ _ _ _ (X σ).live (priorProduct_ne Q m σ hs),
    priorProduct_price Q m σ hs]

omit [IsGalois ℚ E] [FiniteDimensional F E] in
theorem bothMinors_eq :
    firstMinors X n C + nextMinors Y n D = index n * (bothTotal X Y - bothCut Q φ m/2) := by
  have he : nextMinors Y n D = index n * (∑ σ, (price (rawSecond Y σ) - B.L -
      (liftCut Q m σ (beforeCut σ) + liftCut Q m σ (univ.erase σ))/2)) := by
    unfold nextMinors
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have hs : σ ∉ beforeCut σ := by simp [beforeCut]
    have ht : σ ∉ univ.erase σ := notMem_erase _ _
    have h₁ := priorProduct_ne Q m σ hs
    have h₂ := priorProduct_ne Q m σ ht
    rw [rawSecond,discounted_eq _ _ _ _ _ (Y σ).live (mul_ne_zero h₁ h₂),price_mul h₁ h₂,
      priorProduct_price Q m σ hs,priorProduct_price Q m σ ht]
  rw [firstMinors_eq,he,sum_sub_distrib,← sum_div,sum_add_distrib]
  unfold bothTotal bothCut firstCut
  ring

include W hr hF in
theorem firstMinor_lower (h : B.Realizes u b) (hc : ComparableTeich P) :
    index n * (finrank F E * firstValue u x + deltaLocal F E p / 2) ≤ firstMinors X n C := by
  rw [firstMinors_eq]
  exact mul_le_mul_of_nonneg_left (firstResult W hr hF X h hc) (by unfold index; positivity)

include W hr hF in
theorem bothMinor_lower (h : B.Realizes u b) (hc : ComparableTeich P) :
    index n * (finrank F E * secondValue u b x + 4 * deltaLocal F E p / 2) ≤
      firstMinors X n C + nextMinors Y n D := by
  rw [bothMinors_eq]
  exact mul_le_mul_of_nonneg_left (bothResult W hr hF X Y h hc) (by unfold index; positivity)

end
end Erdos137.Relative
#print axioms Erdos137.Relative.firstMinor_lower
#print axioms Erdos137.Relative.bothMinor_lower
