import PriceMixedTest
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Erdos364.Relative Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E]
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ}
  (V U : Whole m k → Actual E) (r : ℕ) (X : ℝ)
  {B : Type} [Fintype B] (D : B → Band) (t : B → ℝ)
  (d : B → Branch E r → Fin (n+1) → ℕ) (f : Flag F) {χ : ℂ_[v.resPrime]} {ω : ℝ}
  (hω : 0 ≤ ω) (hχ : ‖χ‖ = Real.exp (-ω))
  (z : Fin 2 → 𝓞 E)
  (Y : γ → Fin (n+1) ⊕ Whole m k → 𝓞 E) (a : Whole m k → γ)
  (o : Option (Whole m k) → ℕ) (C : ℝ)

local notation "Z" => Fin (n+1) ⊕ Whole m k
local notation "Γ" => γ ⊕ (Fin (n+1) ⊕ Whole m k)

open WindowPrice Profile Erdos137.Scalar.Frame.Cold Jets.FlagOverlap
variable {Y₁ Y₂ : Type} [Finite Y₁] [Finite Y₂] [Nonempty Y₁] [Nonempty Y₂]
  {A₁ : Env Y₁} {A₂ : Env Y₂} {κ : ℝ}
  {L₀ : ScaledModel v κ} {c : Cut}

def Ground {J : Type} (C : J → Cut) (x : J → Y₁ → Γ → 𝓞 E)
    (h : J → ℝ) (H : ℝ) (s : ℕ) (T : Test E A₁) (L : ScaledModel v κ) : Prop :=
  ∀ W : World L.series, ∀ y, W.Sees (T.read L) y → ∀ i j,
    W.HasTapMod (C i) (h i) 0 (fun n w => x i (y n w) j) ∧
    W.HasTapMod (C i) H s (fun n w => x i (y n w) j)

def Tagged {J : Type} (C : J → Cut) (x : J → Y₁ → Γ → 𝓞 E)
    (H : ℝ) (T : Test E A₁) (L : ScaledModel v κ) : Prop :=
  ∀ W : World L.series, ∀ y, W.Sees (T.read L) y →
    ∀ u l i j, 0 < marks v r X (t l) (V i) j → ∃ A : Band,
      Emits L W j.2⁻¹ (C u).J A (marks v r X (t l) (V i) j) H
        (fun n w => x u (y n w) (.inl (a i))) ∧
      ∀ y ∈ D l, freq v κ j.1.val * y ∈ A

variable {v V U r X t d f Y a o D} [Profiles]
set_option maxHeartbeats 1800000 in
theorem SharedBatch.exchange {value : B → ℝ} (h : SharedBatch v V U r X D t d f Y a o P value)
    (hP : P.Lifts) (hD : ∀ i, (D i).hi ≤ v.resPrime.val) :
    ∃ w : ℝ, 0 ≤ w ∧ (n:ℝ)/2*f.w ≤ w ∧ ∀ R : ℝ, ∃ l : ℕ,
      ∀ (H : ℝ) (top : Option (Whole m k) → ℝ) (s N : ℕ), [NeZero s] → [NeZero N] →
      Pace o top R w → s*v.resPrime.val^l ∣ N →
      ∀ {κ : ℝ}, 0 < κ → ∀ (W : WindowPrice.System E)
      {J Y₁ Y₂ : Type} [Fintype J] [Finite Y₁] [Finite Y₂] [Nonempty Y₁] [Nonempty Y₂]
      {A₁ : Env Y₁} {A₂ : Env Y₂} {C : J → Cut} {x : J → Y₁ → Γ → 𝓞 E} {z : J → Y₂ → Γ → 𝓞 E}
      (T₁ : Test E A₁) (T₂ : Test E A₂) (hx : ∀ i, A₁.Typed (C i).I (x i))
      (hz : ∀ i, A₂.Typed (C i).I (z i)) (d₀ : J → ℝ),
      (∀ u, 0 ≤ d₀ u) → (∀ u, R ≤ H - d₀ u) →
      (∀ u i j k, marks v r X (t i) (V j) k * (natDepth v.resPrime s /
        (v.resPrime.val:ℝ)^k.1.val) ≤ (D i).lo * (H-d₀ u-R)) →
      (∀ L : ScaledModel v κ, Ground v C x d₀ H s T₁ L ∧ Ground v C z d₀ H s T₂ L ∧
        Tagged v V r X D t a C x H T₁ L) →
      let G := hotRows f Y
      let heights u j := d₀ u + panelDepth top R n f γ j
      (W.W v κ).cost (alone hx G heights T₁) +
        (W.W v κ).cost (T₂ + ∑ i, stamp (hz i) H N) ≤
        (W.W v κ).cost (mixed hx hz G heights T₁ T₂) +
        ∑ u, (C u).J.mass * ((H - d₀ u) *
          (Nat.card (Γ) * (Module.finrank ℚ E * (Real.log N - Real.log s))) -
          ∑ i, (value i + nominal v U r X D t d top i)) := by
  obtain ⟨w,hw,hf,hq⟩ := h.pay hP hD
  refine ⟨w,hw,hf,fun R => ?_⟩
  obtain ⟨l,hl⟩ := hq R
  refine ⟨l,?_⟩
  intro H top s N _ _ hp hs κ hk W J Y₁ Y₂ _ _ _ _ _ A₁ A₂ C x z T₁ T₂ hx hz d₀ hd hH hg hb G heights
  apply mixed_price hx hz G heights T₁ T₂ W hk (fun i => stamp (hz i) H N)
  intro L i
  have ha := hl (H-d₀ i) (d₀ i) top s N (hH i) hp (hd i) hs (hg i) hk L
    (C i) (x i) (z i) ((mixed hx hz G heights T₁ T₂).read L) (hz i)
  rw [show d₀ i + (H-d₀ i) = H by ring] at ha
  apply ha
  intro W y hy
  obtain ⟨h₁,h₂,h₃⟩ := mixed_seen hx hz G heights T₁ T₂ hy
  obtain ⟨hb₁,hb₂,hb₃⟩ := hb L
  have he := hb₁ W _ h₁ i
  have he' := hb₂ W _ h₂ i
  simp only [show d₀ i + (H-d₀ i) = H by ring]
  exact ⟨fun j => (he j).1,fun j => (he' j).1,fun j => (he j).2,fun j => (he' j).2,
    h₃ i,hb₃ W _ h₁ i⟩
end
end Erdos137.Price
#print axioms Erdos137.Price.SharedBatch.exchange
