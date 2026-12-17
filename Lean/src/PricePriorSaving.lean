import PricePriorApplication
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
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

set_option maxHeartbeats 3000000 in
include hm hg hu hP in
theorem prior_saving (hz : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0)
    (hc : ∀ i g y, 0 < y → (cutVal t g y (V i) : ℝ) = observe t (V i) g y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u : ℝ, 0 ≤ u ∧
    ∀ {G : ℕ} (B : Signals I E X Z G)
      {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Z → Sector} {J : Sector}
      (F : Group B e H f J) (Y : Stage E F.work.env) (hY : Y.Flat)
      (s T : ℝ) (k N : ℕ), [NeZero N] → v.resPrime.val^k ∣ N →
    C*(1+k*log v.resPrime.val) ≤ s*T → u ≤ s*B.H →
    fixed B f → (∀ j, s*T ≤ s*H j) → e < 1 →
    (∀ i : Parts X Z, ∀ d : ℕ, portion i = 1/(2:ℝ)^d →
      (Calendar.pad G).z ≤ (1-e)^d ∧ levelTop (s*T) d ≤ s*B.H) →
    let S := loaded B F Y hY
    ∀ aux : Test E S.env, aux.Pure → (∃ R, aux = auxiliary B F Y hY + R) →
    let prior := (S.scheduledPlan hζ V U fee D A (aux + (show Test E S.env from rawPrefix B F Y N T))).test
    let residual := (S.scheduledPlan hζ V U fee D A aux).rest
    ∀ (W : WindowPrice.System E) (δ : ℝ), s ∈ Set.Icc (0:ℝ) 1 →
    W.C.cost residual + (markerBudget hζ V fee D B + entryBudget B J T N) ≤
      W.C.cost prior + δ →
    ∀ {Y₂ : Type} [Finite Y₂] [Nonempty Y₂] {A₂ : Env Y₂} (U₂ : Test E A₂), U₂.Pure →
    ∀ {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
      {c : ι → Cut} {x : ι → S.S → β → 𝓞 E} {z : ι → Y₂ → β → 𝓞 E}
      (hx : ∀ i, S.env.Typed (c i).I (x i)) (hz : ∀ i, A₂.Typed (c i).I (z i))
      (L : α → β → 𝓞 E) (h : ι → α → ℝ) (D₀ : ℝ), 0 ≤ D₀ → (∀ i j, h i j ≤ D₀) →
    ∀ {M₁ M₂ : Type} {I₁ I₂ : Sector} {f₁ : S.S → M₁} {f₂ : Y₂ → M₂},
      S.env.Typed I₁ f₁ → A₂.Typed I₂ f₂ →
      ∀ (F₁ : ι → M₁ → β → 𝓞 E) (F₂ : ι → M₂ → β → 𝓞 E),
      (∀ i, x i = F₁ i ∘ f₁) → (∀ i, z i = F₂ i ∘ f₂) →
      let M₀ := mixed hx hz L h prior U₂
      (markerSaving hζ v V fee D B + entrySaving (t:=t) hζ v V B J k) -
        s*(δ + (rawSize I₁ f₁ D₀ + rawSize I₂ f₂ D₀)) ≤
        W.C.cost M₀ - (W.W v B.κ).cost M₀ := by
  obtain ⟨C,hC,u,hu',h⟩ := shadow_bound hζ hm hg hu v hP V U fee D A hz hc
  refine ⟨C,hC,u,hu',?_⟩
  intro G B e H f J F Y hY s T k N _ hN hT hm' hf hH he hh S aux hp ha prior residual
    W δ hs hcost Y₂ _ _ A₂ U₂ hU₂ ι α β _ _ _ c x z hx hz' L height D₀ hD₀ high
    M₁ M₂ I₁ I₂ f₁ f₂ hf₁ hf₂ F₁ F₂ h₁ h₂
  have hres : residual.Pure := by
    unfold residual Signals.scheduledPlan nowPlan pool
    exact catalog_pure _ _ _ _ hp
  have hw := h B F Y hY s T k N hN hT hm' hf hH he hh aux hp ha
  exact mixed_gain hx hz' L height W B.hk hs U₂ hres hU₂ hcost hw hf₁ hf₂ hD₀ high F₁ F₂ h₁ h₂
end
end Erdos137.Price
#print axioms Erdos137.Price.prior_saving
