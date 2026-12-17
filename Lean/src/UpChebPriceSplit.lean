import UpChebPriceSeen
import PriceWarmGap
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  {K : Type} [Field K] [NumberField K] [Algebra K E] {r : 𝓞 F} (hr : r^2=3)
  {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  {X Y N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
  (D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j))
  (A : Arrangement hζ V U fee D)
  (v : FinPlace E) {P : Jets.Prism v.resPrime E}
  (L : GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) → Coordinates (2*N) (Whole m k) → 𝓞 E)
  (o : Option (Whole m k) → ℕ)
local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2*N) (Whole m k)


open Filter Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
variable {K₁ : Type} [Field K₁] [NumberField K₁] [IsGalois ℚ K₁] [Algebra K₁ E]
  (hm : M.Prime) (hg : IntermediateField.adjoin K₁ ({ζ} : Set E) = ⊤) (hu : Up.good K₁ M)

set_option maxHeartbeats 4500000 in
include hm hg hu in
theorem LocalBatch.paid {gain : ℝ}
    (h : LocalBatch v X V U (fl v) L Sum.inl o P A.m gain) (hP : P.Lifts)
    (hz₀ : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0)
    (hc : ∀ i g y, 0 < y → (cutVal t g y (V i) : ℝ) = observe t (V i) g y)
    (K₀ C₀ η : ℝ) (hη : 0 < η) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∃ w : ℝ, 0 ≤ w ∧ ((2*N:ℕ):ℝ)/2*(fl v).w ≤ w ∧ ∀ R : ℝ, ∃ l : ℕ,
    ∀ᶠ G : ℕ in atTop, ∀ (top : Option (Whole m k) → ℝ) (s N₁ : ℕ), [NeZero s] → [NeZero N₁] →
      Pace o top R w → s*v.resPrime.val^l ∣ N₁ →
      ∀ (W : WindowPrice.System E) (p : Assembly W A G s) (d : ℕ), v.resPrime.val^d ∣ s →
      d * Real.log v.resPrime.val ≤ K₀ * (G:ℝ)^40 → p.s = ((G:ℝ)^190)⁻¹ →
      p.T = (G:ℝ)^250 → p.B.H = (G:ℝ)^300 → Jets.Lower E →
      ∀ {Z Y₂ : Type} [Fintype Z] [Finite Y₂] [Nonempty Y₂] {A₂ : Env Y₂}
        (c : Run Z p.signals o N) (T₂ : Test E A₂) {z : Z → Y₂ → Γ → 𝓞 E}
        (hz : ∀ j, A₂.Typed (c.B.c j).I (z j)) (d₀ : Z → ℝ), T₂.Pure →
      (∀ j, c.d j = d₀ j + R) → (∀ j r, c.B.top j r = d₀ j + top r) →
      (∀ u, 0 ≤ d₀ u) → (∀ u, R ≤ p.T - d₀ u) →
      (∀ u, c₀ * |natDepth v.resPrime s| ≤ p.T-d₀ u-R) →
      c.aux = p.aux (basal (boardValues_typed c.B c.ht) d₀) →
      (∀ j, (c.B.c j).J = p.J) → (∑ u, (c.B.c u).J.mass) = p.signals.scale →
      ∀ (b : Z → Whole m k → p.B.J × Fin (Calendar.batch G) → 𝓞 E),
      (∀ j i, c.B.Φ j (Pi.single (.inl (.inl i)) 1) =
        mix p.B p.F (extraStage p.B p.F p.Y p.A₁) i (b j i)) →
      ∀ {Q : Type} [Finite Q] (g : p.Y₁ → Q),
      (∀ u w : p.signals.S, p.xmod u.1 = p.xmod w.1 → g u.2 = g w.2 →
        ∀ i j, modO s (boardValues c.B i u j) = modO s (boardValues c.B i w j)) →
      (∀ L₀ : ScaledModel v p.signals.κ, Read.tap (up p.T) (fun _ => g) ≤ p.U₁.read L₀ ∧
        Ground v c.B.c z d₀ p.T s T₂ L₀) →
      let T₁ := (p.signals.scheduledPlan hζ V U fee D A c.aux).test
      let G₁ := hotRows (fl v) L
      let heights u j := d₀ u + panelDepth top R (2*N) (fl v) (I₀) j
      let r₀ := Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L c
      let Y := mixed (boardValues_typed c.B c.ht) hz G₁ heights T₁ T₂
      ∀ D₀ : ℝ, 0 ≤ D₀ → (∀ i, d₀ i ≤ D₀) → (∀ i j, heights i j ≤ D₀) →
      ∀ {M₁ M₂ : Type} {I₁ I₂ : Sector} {f₁ : p.signals.S → M₁} {f₂ : Y₂ → M₂},
      p.signals.env.Typed I₁ f₁ → A₂.Typed I₂ f₂ →
      ∀ (F₁ : Z → M₁ → Γ → 𝓞 E) (F₂ : Z → M₂ → Γ → 𝓞 E),
      (∀ i, boardValues c.B i = F₁ i ∘ f₁) → (∀ i, z i = F₂ i ∘ f₂) →
      p.ε + p.δ + (p.F.work.join p.Y).err + 2*rawSize I₁ f₁ D₀ + rawSize I₂ f₂ D₀ ≤
        p.B.scale * (C₀ * (G:ℝ)^110) →
      priorRate hζ v V fee D + (∑ i, (packet hζ 1 t (V i)).R) * (d * Real.log v.resPrime.val)
        + gain - η - prefixGap W v p.signals.κ p.signals.scale T₂ hz d₀ p.T s N₁ -
          coldGap W p.signals.scale T₂ Y (r₀.cold W) (panelMass (t:=t) N X U top) ≤
        (r₀.cold W - r₀.warm W v)/p.signals.scale := by
  obtain ⟨c,hc',w,hw,hf,hq⟩ := LocalBatch.run_loss (a:=a) (q:=q) (i:=i) hr hζ V U fee D A v L o h hP
  refine ⟨c,hc',w,hw,hf,fun R => ?_⟩
  obtain ⟨l,hl⟩ := hq R
  refine ⟨l,?_⟩
  filter_upwards [run_prior_eventually (n:=N) hζ hm hg hu v hP V U fee D A K₀ C₀ η hη hz₀ hc,
    eventually_gt_atTop (0:ℕ)] with G hp hG
  intro top s N₁ _ _ pace hd W p d hd' hK hs ht hh lower Z Y₂ _ _ _ A₂ u T₂ z hz d₀ h₂
    hd₀ htop h₀ h₁ hdepth he hj hmass b hb Q _ g hmod hread T₁ G₁ heights rx Y' D₀ hD hb₀
    high M₁ M₂ I₁ I₂ f₁ f₂ hf₁ hf₂ F₁ F₂ hF₁ hF₂ hb'
  have hpaid := hp W p d hd' hK hs ht hh lower u d₀ he T₂ h₂ hz G₁ heights D₀ hD hb₀ high
    hf₁ hf₂ F₁ F₂ hF₁ hF₂ hb'
  have hs' : 0 < p.s := by rw [hs]; positivity
  have hrun := hl p.T top s N₁ pace hd W p.signals u T₂ hz d₀ hd₀ htop h₀ h₁ hdepth
    (fun L₀ => by
      have hx := p.ready u d₀ hs' he hj b hb g hmod L₀ (hread L₀).1
      exact ⟨hx.1,(hread L₀).2,hx.2⟩)
  dsimp only at hrun
  rw [hmass] at hrun
  exact split_gap p.signals.scale_pos hpaid hrun

end
end Erdos137.Price
#print axioms Erdos137.Price.LocalBatch.paid
