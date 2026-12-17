import PricePriorTrimPaid
import PricePriorSide
import PricePriorTotal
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

set_option maxHeartbeats 3000000 in
include hm hg hu hP in
theorem three_gain (hz : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0)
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
    ∀ (W : WindowPrice.System E) (R : Test E S.env) {ι₀ : Type} [Fintype ι₀]
      (a : ι₀ → Track E B.env) (o : Finset ι₀) (ε δ : ℝ),
    s ∈ Set.Icc (0:ℝ) 1 → J.mass = B.ω₀ → R.Pure → Lower E →
    ∀ {R₀ Q : Type} [Fintype R₀] [AddCommGroup Q] [Finite Q]
      {r : R₀ → Query E (B.J × I → Vec E (batch G)) J}
      {w : Page E (B.J × I) (batch G) J},
      Journey W r w (page F (Track.archive a) (archivedCost a univ)) δ →
    ∀ (code : (B.J × I → Vec E (batch G)) → Q)
      (φ : Q →+ ((B.J × I) × Fin (batch G) → ModO E N)), Function.Surjective φ →
      (∀ z i, φ (code z) i = modO N (Prior.flat z i)) → 0 ≤ T → Coded code r T →
      J.mass*T*log (Nat.card Q) ≤ w.net W r + ε →
    ∀ {b : ℝ}, 0 ≤ B.H → WarmUB W.v₀ 0 R 0 b → (∀ i ∈ o, 0 ≤ (a i).height) →
      ∀ d : ι₀ → Band, (∀ i ∈ oᶜ, enlarged (a i) (d i) G) →
      (∀ i ∈ oᶜ, Inside B hζ V U fee D A (trim (a i) (d i))) →
    let aux := priorAux B F Y hY R a o
    let prior := (S.scheduledPlan hζ V U fee D A (aux + (show Test E S.env from rawPrefix B F Y N T))).test
    let debt := priorDebt B F Y hζ V U fee D A (fun i => trim (a i) (d i)) o b ε δ
    ∀ {Y₁ : Type} [Finite Y₁] [Nonempty Y₁] {A₁ : Env Y₁} (U₁ : Test E A₁)
      (Q₁ : Test E (S.env.prod A₁)) {b₁ : ℝ}, U₁.Pure → Q₁.Pure → WarmUB W.v₀ 0 Q₁ 0 b₁ →
    ∀ {Y₂ : Type} [Finite Y₂] [Nonempty Y₂] {A₂ : Env Y₂} (U₂ : Test E A₂), U₂.Pure →
    ∀ {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
      {c : ι → Cut} {x : ι → S.S × Y₁ → β → 𝓞 E} {z : ι → Y₂ → β → 𝓞 E}
      (hx : ∀ i, (S.env.prod A₁).Typed (c i).I (x i)) (hz : ∀ i, A₂.Typed (c i).I (z i))
      (L : α → β → 𝓞 E) (h : ι → α → ℝ) (D₀ : ℝ), 0 ≤ D₀ → (∀ i j, h i j ≤ D₀) →
    ∀ {M₁ M₂ : Type} {I₁ I₂ : Sector} {f₁ : S.S × Y₁ → M₁} {f₂ : Y₂ → M₂},
      (S.env.prod A₁).Typed I₁ f₁ → A₂.Typed I₂ f₂ →
      ∀ (F₁ : ι → M₁ → β → 𝓞 E) (F₂ : ι → M₂ → β → 𝓞 E),
      (∀ i, x i = F₁ i ∘ f₁) → (∀ i, z i = F₂ i ∘ f₂) →
      let M₀ := mixed hx hz L h (withSide U₁ Q₁ prior) U₂
      priorRate hζ v V fee D + (∑ i, (packet hζ 1 t (V i)).R) * (k * log v.resPrime.val) -
        (eps G * priorError hζ v V fee D + s*(debt + b₁ + (rawSize I₁ f₁ D₀ + rawSize I₂ f₂ D₀))/B.scale)
      ≤ (W.C.cost M₀ - (W.W v B.κ).cost M₀)/B.scale := by
  obtain ⟨C,hC,u,hu',h⟩ := shadow_bound hζ hm hg hu v hP V U fee D A hz hc
  refine ⟨C,hC,u,hu',?_⟩
  intro G B e H f J F Y hY s T k N _ hN hT hm' hf hH he hh S W R ι₀ _ a o ε δ
    hs hJ hp lower R₀ Q _ _ _ r w hj code φ hφ heq ht hc' h₀ b hB hr ho d hen hi aux prior debt
    Y₁ _ _ A₁ U₁ Q₁ b₁ hU₁ hQ₁ hq₁ Y₂ _ _ A₂ U₂ hU₂ ι α β _ _ _ c x z hx hz' L height D₀ hD₀ high
    M₁ M₂ I₁ I₂ f₁ f₂ hf₁ hf₂ F₁ F₂ h₁ h₂
  have hcold := trim_paid B F Y hY hζ V U fee D A W R a o ε δ T N lower hj code φ hφ
    heq ht hc' h₀ hB hr ho d hen hi
  have hp' : aux.Pure := (Test.all_add ..).mpr
    ⟨(aux_taps B F Y hY).pure,tail_pure B F Y hY R a o hp⟩
  have hw := h B F Y hY s T k N hN hT hm' hf hH he hh aux hp' ⟨_,rfl⟩
  have hres : (S.scheduledPlan hζ V U fee D A aux).rest.Pure := by
    unfold Signals.scheduledPlan nowPlan pool
    exact catalog_pure _ _ _ _ hp'
  exact prior_normalize hζ v V fee D B hJ k
    (mixed_gain hx hz' L height W B.hk hs U₂ (side_pure U₁ Q₁ hres hU₁ hQ₁) hU₂
      (side_cold U₁ Q₁ W hcold hq₁) (side_warm U₁ Q₁ hw)
      hf₁ hf₂ hD₀ high F₁ F₂ h₁ h₂)

end
end Erdos137.Price
#print axioms Erdos137.Price.three_gain
