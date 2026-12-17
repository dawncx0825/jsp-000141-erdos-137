import ContactWitness
import ContactDisc

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois ℚ E]
  {P : Prism p F} {Q : Prism p E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x u b : ℝ} {B : ShiftedJet P (m,φ) c d x}
  {A : Along (algebraMap F E) P Q}
  (W : ∀ t : E →+* E, Nonempty (Along t Q Q))
  {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2)

variable [LinearOrder (fiber (algebraMap F E) φ)]

def beforeCut (σ : (fiber (algebraMap F E) φ)) := univ.filter (· < σ)

variable (X : ∀ σ : (fiber (algebraMap F E) φ), LayerOne B A σ (beforeCut σ))
  (Y : ∀ σ : (fiber (algebraMap F E) φ), LayerTwo B A σ (beforeCut σ))

def rawFirst (σ : (fiber (algebraMap F E) φ)) := Q.ev (m,σ.val) (B.liftedRow A (X σ).a (X σ).t)
def rawSecond (σ : (fiber (algebraMap F E) φ)) := Q.ev (m,σ.val) (Y σ).z

def firstCut (Q : Prism p E) (φ : F →+* ℂ_[p]) (m : ℕ)
    [LinearOrder (fiber (algebraMap F E) φ)] :=
  ∑ σ : fiber (algebraMap F E) φ, liftCut Q m σ (beforeCut σ)

def bothCut (Q : Prism p E) (φ : F →+* ℂ_[p]) (m : ℕ)
    [LinearOrder (fiber (algebraMap F E) φ)] :=
  2 * firstCut Q φ m + ∑ σ : fiber (algebraMap F E) φ, liftCut Q m σ (univ.erase σ)

def firstTotal := ∑ σ : (fiber (algebraMap F E) φ), (Scalar.price (rawFirst X σ) - B.L)
def bothTotal := firstTotal X + ∑ σ : (fiber (algebraMap F E) φ), (Scalar.price (rawSecond Y σ) - B.L)

omit [IsGalois ℚ E] in
theorem firstTotal_ge (h : B.Realizes u b) (hc : ComparableTeich P) :
    finrank F E * firstValue u x + firstCut Q φ m ≤ firstTotal X := by
  have hh := sum_le_sum (s := univ) (fun σ _ =>
    show firstValue u x + liftCut Q m σ (beforeCut σ) ≤
      Scalar.price (rawFirst X σ) - B.L by
      have h' := h.first_layer A hc σ _ _ _ (X σ).live (X σ).old
      unfold rawFirst
      linarith)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,fiber_card,nsmul_eq_mul] at hh
  exact hh

omit [IsGalois ℚ E] in
include hF in
theorem bothTotal_ge (h : B.Realizes u b) (hc : ComparableTeich P) :
    finrank F E * secondValue u b x + bothCut Q φ m ≤ bothTotal X Y := by
  have hh := sum_le_sum (s := univ) (fun σ _ =>
    show secondValue u b x - firstValue u x + liftCut Q m σ (beforeCut σ) +
      liftCut Q m σ (univ.erase σ) ≤ Scalar.price (rawSecond Y σ) - B.L by
      have h' := h.second_layer A hc hF σ _ _ _ _ (Y σ).eq (Y σ).live (Y σ).first (Y σ).old
      unfold rawSecond
      linarith)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_coe,
    fiber_card,nsmul_eq_mul] at hh
  have h₁ := firstTotal_ge X h hc
  unfold bothTotal bothCut firstCut
  unfold firstCut at h₁
  linarith

include W hr hF in
theorem firstResult (h : B.Realizes u b) (hc : ComparableTeich P) :
    finrank F E * firstValue u x + deltaLocal F E p / 2 ≤
      firstTotal X - firstCut Q φ m / 2 := by
  have hf : deltaLocal F E p ≤ firstCut Q φ m := forwardCut A W hr hF m φ
  linarith [firstTotal_ge X h hc]

include W hr hF in
theorem bothResult (h : B.Realizes u b) (hc : ComparableTeich P) :
    finrank F E * secondValue u b x + 4 * deltaLocal F E p / 2 ≤
      bothTotal X Y - bothCut Q φ m / 2 := by
  have hf : deltaLocal F E p ≤ firstCut Q φ m := forwardCut A W hr hF m φ
  have h₂ : 4 * deltaLocal F E p ≤ bothCut Q φ m := by
    unfold bothCut
    linarith [fullCut A W hr hF m φ]
  linarith [bothTotal_ge hF X Y h hc]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.firstResult
#print axioms Erdos137.Relative.bothResult
