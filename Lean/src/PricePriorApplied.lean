import PricePriorAssembly
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [IsGalois ℚ E] [IsTotallyComplex E] [Algebra K E] [IsGalois ℚ K] {M X Z : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {P : Prism v.resPrime E} (hP : P.Lifts)
  {I : Type} [Fintype I] {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)

set_option maxHeartbeats 2400000 in
include hm hg hu hP in
theorem applied_gain (hz : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0)
    (hc : ∀ i g y, 0 < y → (cutVal t g y (V i) : ℝ) = observe t (V i) g y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u : ℝ, 0 ≤ u ∧
    ∀ {G N : ℕ} [NeZero N] (W : WindowPrice.System E) (p : Assembly W A G N)
      (k : ℕ), v.resPrime.val^k ∣ N →
    C*(1+k*log v.resPrime.val) ≤ p.s*p.T → u ≤ p.s*p.B.H → Lower E →
    ∀ (Q₁ : Test E p.signals.env) {b₁ : ℝ}, Q₁.Pure → WarmUB W.v₀ 0 Q₁ 0 b₁ →
    let prior := (p.signals.scheduledPlan hζ V U fee D A (p.aux Q₁)).test
    ∀ {Y₂ : Type} [Finite Y₂] [Nonempty Y₂] {A₂ : Env Y₂} (U₂ : Test E A₂), U₂.Pure →
    ∀ {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
      {c : ι → Cut} {x : ι → p.signals.S → β → 𝓞 E} {z : ι → Y₂ → β → 𝓞 E}
      (hx : ∀ i, p.signals.env.Typed (c i).I (x i)) (hz : ∀ i, A₂.Typed (c i).I (z i))
      (L : α → β → 𝓞 E) (h : ι → α → ℝ) (D₀ : ℝ), 0 ≤ D₀ → (∀ i j, h i j ≤ D₀) →
    ∀ {M₁ M₂ : Type} {I₁ I₂ : Sector} {f₁ : p.signals.S → M₁} {f₂ : Y₂ → M₂},
      p.signals.env.Typed I₁ f₁ → A₂.Typed I₂ f₂ →
      ∀ (F₁ : ι → M₁ → β → 𝓞 E) (F₂ : ι → M₂ → β → 𝓞 E),
      (∀ i, x i = F₁ i ∘ f₁) → (∀ i, z i = F₂ i ∘ f₂) →
      let M₀ := mixed hx hz L h prior U₂
      priorRate hζ v V fee D + (∑ i, (packet hζ 1 t (V i)).R) * (k * log v.resPrime.val) -
        (eps G * priorError hζ v V fee D + p.s*(p.errors + b₁ + (rawSize I₁ f₁ D₀ + rawSize I₂ f₂ D₀))/p.signals.scale)
      ≤ (W.C.cost M₀ - (W.W v p.signals.κ).cost M₀)/p.signals.scale := by
  obtain ⟨C,hC,u,hu',h⟩ := three_gain hζ hm hg hu v hP V U fee D A hz hc
  refine ⟨C,hC,u,hu',?_⟩
  intro G N _ W p k hN hT hm' lower Q₁ b₁ hQ₁ hq₁ prior
    Y₂ _ _ A₂ U₂ hU₂ ι α β _ _ _ c x z hx hz' L height D₀ hD₀ high
    M₁ M₂ I₁ I₂ f₁ f₂ hf₁ hf₂ F₁ F₂ h₁ h₂
  have ht : WarmUB W.v₀ 0 (0 : Test E (loaded p.B p.F p.Y p.flatY).env) 0 0 := by
    intro L'
    rw [map_zero]
    exact Read.ub_refl _
  let a := fun i => trim (p.tracks i) (p.core i)
  have hi := matched_inside p.B hζ V U fee D A a p.oldᶜ p.labels p.matched
  have hb := matched_debt p.B p.F p.Y hζ V U fee D A a p.old p.labels p.matched 0 p.ε p.δ
  rw [add_zero] at hb
  have res := h p.B p.F p.Y p.flatY p.s p.T k N hN hT hm' p.hf p.limit p.small p.levels
    W 0 p.tracks p.old p.ε p.δ p.hs p.hj (Test.all_zero _) lower p.journey
    p.code p.φ p.surj p.mod_eq p.ht p.coded p.start p.hb ht p.old_top p.core
    p.enlarged_band hi p.U₁ Q₁ p.pureY hQ₁ hq₁ U₂ hU₂ hx hz' L height D₀ hD₀ high hf₁ hf₂
    F₁ F₂ h₁ h₂
  dsimp only at res
  rw [hb] at res
  have hprior : prior = (show Test E p.signals.env from withSide p.U₁
      (show Test E ((loaded p.B p.F p.Y p.flatY).env.prod p.A₁) from Q₁)
      ((loaded p.B p.F p.Y p.flatY).scheduledPlan hζ V U fee D A
       (primaryAux p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T)).test) :=
    full_plan p.B p.F p.Y p.flatY hζ V U fee D A 0 p.tracks p.old N p.T p.U₁ Q₁
  rw [hprior]
  exact res
end
end Erdos137.Price
#print axioms Erdos137.Price.applied_gain
