import PriceOffer
import PriceActualLow
namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal ProbeCalculus Cone
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))



variable {ι : Type} {μ : Ultrafilter ι} (L₀ : Series μ)
  {γ : Type} [Fintype γ] [DecidableEq γ]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Algebra K E]
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hgood : Up.good K M)

set_option maxHeartbeats 1500000 in
include d hw ht hg hgood in
theorem actual_offer (l : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ 1)
    (z : Fin 2 → 𝓞 E) {a : E} (hz : (z 0:E) ≠ 0) (ha : (z 1:E) = (z 0:E)*a)
    (hA : ∀ x, A x = Up.markMatrix a x) (w₀ : FinPlace E) (D : ℕ)
    (hD : 3 ≤ D) {D₀ : LocalPair F E w₀.resPrime} {b : 𝓞 F} {f : Erdos364.Relative.Flag F}
    (hb : b^2 = 3) (hfit : f.Fits b w₀ (fun i => (z i:E))) (S : Selected w₀ D₀ z f)
    (hX : 9 ≤ (X:ℝ)) {ε : ℝ} (hε : 0 < ε)
    (c : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → ℕ)
    (G : γ → Coordinates (2*(r*q)) (Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k) → 𝓞 E)
    (e : Inputs (family hζ hm hf hF Y A hd) r (2*(r*q)) k → γ)
    (he : Function.Injective e) (hc : ∀ i, ((c i:𝓞 E):E) ≠ 0)
    (hG : ∀ i j, (G (e i) j:E) = ((c i:𝓞 E):E) * rows P l i j) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let m := fun i => spanLines r n (Fintype.card (C.J i))
    let L := splitCount (hu:=hu) P
    let o := position m k L

    let θ (j : Price.Branch E D) := (baseEquiv hF).symm j.2
    let M₀ (j : Price.Branch E D) :=
      selectedOrder (r*q) X (θ j).2 (level_ge w₀ ht₀ ht₁ j.1.val)
    let gain := S.realRate hζ V U X t n D t₀ +
      index n * finrank F E * rowRate w₀ a t₀ - scaledDetRate (hu:=hu) P l act V c w₀ D t t₀
    ∃ ω : ℝ, f.w/t₀ < ω ∧ ω < f.w/t₀+ε ∧
      Offer hζ w₀ V U D t t₀ M₀ f G e (fun i => o (part i)) L₀ D₀.Q ω (gain - ε) := by
  intro C act n V U m L o θ M₀ gain
  obtain ⟨hmass,h⟩ := actual_low (hu:=hu) d hw ht P L₀ l ht₀ ht₁ z hz ha hA w₀ D c G e hc hG
  exact warm_offer hF hζ hm hg hgood w₀ V U t e
    (scaledDetRate (hu:=hu) P l act V c w₀ D t t₀) hfit hb hD hX ht₀ ht₁ hε hz ha S G
      (fun i => o (part i)) he h hmass

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.actual_offer
