import PricePriorApplied
import UpChebPriceLoss
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Taps Erdos137.Taps.Panel
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [IsGalois ℚ E] [IsTotallyComplex E] [Algebra K E] [IsGalois ℚ K] {M X Z : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {P : Prism v.resPrime E} (hP : P.Lifts)
  {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)

local notation "Γ" => (GraphIndex I (Coordinates (2*n) I) ⊕ Coordinates (2*n) I)

set_option maxHeartbeats 2400000 in
include hm hg hu hP in
theorem run_prior (hz : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0)
    (hc : ∀ i g y, 0 < y → (cutVal t g y (V i) : ℝ) = observe t (V i) g y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u : ℝ, 0 ≤ u ∧
    ∀ {G N : ℕ} [NeZero N] (W : WindowPrice.System E) (p : Assembly W A G N)
      (k : ℕ), v.resPrime.val^k ∣ N →
    C*(1+k*log v.resPrime.val) ≤ p.s*p.T → u ≤ p.s*p.B.H → Lower E →
    ∀ {J : Type} [Fintype J] {o : Option I → ℕ} (c : Run J p.signals o n)
      (d₀ : J → ℝ),
      c.aux = p.aux (basal (boardValues_typed c.B c.ht) d₀) →
    let prior := (p.signals.scheduledPlan hζ V U fee D A c.aux).test
    ∀ {Y₂ : Type} [Finite Y₂] [Nonempty Y₂] {A₂ : Env Y₂} (U₂ : Test E A₂), U₂.Pure →
    ∀ {α : Type} [Fintype α] {z : J → Y₂ → Γ → 𝓞 E}
      (hz : ∀ i, A₂.Typed (c.B.c i).I (z i))
      (L : α → Γ → 𝓞 E) (h : J → α → ℝ) (D₀ : ℝ),
      0 ≤ D₀ → (∀ i, d₀ i ≤ D₀) → (∀ i j, h i j ≤ D₀) →
    ∀ {M₁ M₂ : Type} {I₁ I₂ : Sector} {f₁ : p.signals.S → M₁} {f₂ : Y₂ → M₂},
      p.signals.env.Typed I₁ f₁ → A₂.Typed I₂ f₂ →
      ∀ (F₁ : J → M₁ → Γ → 𝓞 E) (F₂ : J → M₂ → Γ → 𝓞 E),
      (∀ i, boardValues c.B i = F₁ i ∘ f₁) → (∀ i, z i = F₂ i ∘ f₂) →
      let M₀ := mixed (boardValues_typed c.B c.ht) hz L h prior U₂
      priorRate hζ v V fee D + (∑ i, (packet hζ 1 t (V i)).R) * (k * log v.resPrime.val) -
        (eps G * priorError hζ v V fee D +
          p.s*(p.errors + rawSize I₁ f₁ D₀ + (rawSize I₁ f₁ D₀ + rawSize I₂ f₂ D₀))/p.signals.scale)
      ≤ (W.C.cost M₀ - (W.W v p.signals.κ).cost M₀)/p.signals.scale := by
  obtain ⟨C,hC,u,hu',h⟩ := applied_gain hζ hm hg hu v hP V U fee D A hz hc
  refine ⟨C,hC,u,hu',?_⟩
  intro G N _ W p k hN hT hm' lower J _ o c d₀ he prior Y₂ _ _ A₂ U₂ hU₂ α _ z hz' L
    height D₀ hD₀ hb high M₁ M₂ I₁ I₂ f₁ f₂ hf₁ hf₂ F₁ F₂ h₁ h₂
  have hu₁ := basal_upper (boardValues_typed c.B c.ht) d₀ W.v₀ hf₁ hD₀ hb F₁ h₁
  unfold prior
  rw [he]
  exact h W p k hN hT hm' lower _ (basal_taps (boardValues_typed c.B c.ht) d₀).pure hu₁ U₂ hU₂
    (boardValues_typed c.B c.ht) hz' L height D₀ hD₀ high hf₁ hf₂ F₁ F₂ h₁ h₂
end
end Erdos137.Price
#print axioms Erdos137.Price.run_prior
