import PriceTake
import PricePrior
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

def MixedRung (c : Cut) (d₀ H R : ℝ) (top : Option (Whole m k) → ℝ) (s : ℕ)
    (x : Y₁ → Γ → 𝓞 E) (z : Y₂ → Γ → 𝓞 E)
    (M₀ : Read L₀.series (fun _ => A₁.prod A₂)) : Prop :=
  ∀ W : World L₀.series, ∀ y, W.Sees M₀ y →
    let u := fun j i w => x (y i w).1 j
    let w := fun j i ω => z (y i ω).2 j
    (∀ j, W.HasTapMod c d₀ 0 (u j)) ∧
    (∀ j, W.HasTapMod c d₀ 0 (w j)) ∧
    (∀ j, W.HasTapMod c (d₀+H) s (u j)) ∧
    (∀ j, W.HasTapMod c (d₀+H) s (w j)) ∧
    (∀ j, W.HasTapMod c (d₀+panelDepth top R n f γ j) 0
      (fun i ω => ∑ k, hotRows f Y j k * (u k i ω + w k i ω))) ∧
    ∀ l i j, 0 < marks v r X (t l) (V i) j → ∃ A : Band,
      Emits L₀ W j.2⁻¹ c.J A (marks v r X (t l) (V i) j) (d₀+H) (u (.inl (a i))) ∧
      ∀ y ∈ D l, freq v κ j.1.val * y ∈ A

variable {v V U r X t d f Y a o D} [Profiles]
set_option maxHeartbeats 1650000 in
theorem SharedBatch.pay {value : B → ℝ} (h : SharedBatch v V U r X D t d f Y a o P value)
    (hP : P.Lifts) (hD : ∀ i, (D i).hi ≤ v.resPrime.val) :
    ∃ w : ℝ, 0 ≤ w ∧ (n:ℝ)/2*f.w ≤ w ∧ ∀ R : ℝ, ∃ l : ℕ,
      ∀ (H d₀ : ℝ) (top : Option (Whole m k) → ℝ) (s N : ℕ), [NeZero s] → [NeZero N] →
      R ≤ H → Pace o top R w → 0 ≤ d₀ → s*v.resPrime.val^l ∣ N →
      (∀ i j k, marks v r X (t i) (V j) k * (natDepth v.resPrime s /
        (v.resPrime.val:ℝ)^k.1.val) ≤ (D i).lo * (H-R)) →
      ∀ {κ : ℝ}, 0 < κ → ∀ (L₀ : ScaledModel v κ)
      {Y₁ Y₂ : Type} [Finite Y₁] [Finite Y₂] [Nonempty Y₁] [Nonempty Y₂]
      {A₁ : Env Y₁} {A₂ : Env Y₂} (c : Cut) (x : Y₁ → Γ → 𝓞 E) (z : Y₂ → Γ → 𝓞 E)
      (M₀ : Read L₀.series (fun _ => A₁.prod A₂)) (hz : A₂.Typed c.I z),
      MixedRung v V r X D t f Y a (L₀:=L₀) c d₀ H R top s x z M₀ →
      CanPay M₀ ((stamp hz (d₀+H) N).read L₀) (c.J.mass *
        (H * (Nat.card (Γ) * (Module.finrank ℚ E * (Real.log N - Real.log s))) -
        ∑ i, (value i + nominal v U r X D t d top i))) := by
  obtain ⟨w,hw,hf,hq⟩ := h
  refine ⟨w,hw,hf,fun R => ?_⟩
  obtain ⟨l,hl⟩ := hq R
  refine ⟨l,?_⟩
  intro H d₀ top s N is₀ iN hH hp hd hs hg κ hk L₀ Y₁ Y₂ _ _ _ _ A₁ A₂ c x z M₀ hz hm
  have hR : 0 ≤ R := by linarith only [hp.lo none,hp.hi none,hw]
  let J (j : B × Whole m k × Branch E r) := 2*marks v r X (t j.1) (V j.2.1) j.2.2
  obtain ⟨b,T,hT,hb,hr,hn⟩ := available (Erdos364.Relative.available_fixed v P hP)
    L₀ hk (v.resPrime.val * (d₀+H)) r (max l (univ.sup J))
  have h₁ := (le_max_left ..).trans hn
  have h₂ : v.resPrime.val * H ≤ b.energy :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) (Nat.cast_nonneg _)).trans hb
  obtain ⟨Q,_,_,h₃,h₄,h₅,h₆⟩ := hl H top s hH hp hg T c.J hr h₂ h₁
  refine pay_one hz hd hR hH (dvd_mul_right s (v.resPrime.val^l))
    (Nat.mul_dvd_mul_left s (pow_dvd_pow v.resPrime.val h₁)) hs Q h₅ h₆ ?_
  intro W y hy
  obtain ⟨hx,hz',hpx,hpz,hm',he⟩ := hm W y hy
  refine ⟨hz',take_common hd (hR.trans hH) (dvd_mul_right s (v.resPrime.val^b.n))
    _ _ (fun i => (hp.panel hf i).1) hx hz' hpx hpz hm' Q _ h₃ h₄ ?_⟩
  exact take_all hT hd (hR.trans hH)
    (fun i => (mul_le_mul_of_nonneg_right (hD i) (add_nonneg hd (hR.trans hH))).trans hb)
    hr V a hx (fun i j k => ((le_sup (f:=J) (mem_univ (i,j,k))).trans (le_max_right ..)).trans hn) he
end
end Erdos137.Price
#print axioms Erdos137.Price.SharedBatch.pay
