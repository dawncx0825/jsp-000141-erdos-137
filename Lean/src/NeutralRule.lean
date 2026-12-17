/-
Adapted from OpenAI math d8a83e95, OAI/NumberTheory/Beal/NeutralSubstitution/Rule.lean,
Apache License 2.0. Adapted to quadratic flags and relative denominator primes.
-/
import RelativeJetLaws
import OAI.NumberTheory.Beal.NeutralSubstitution.Rule

noncomputable section
set_option autoImplicit false

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Filter
open NeutralSubstitution (Signals)

variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]

/-- A flag acts through the inclusion of the quadratic integers into the extension. -/
def Flag.coeff (f : Flag R) (K : Type) [Field K] [Algebra R K] (i j : Fin 2) : 𝓞 K :=
  RingOfIntegers.mapRingHom (algebraMap R K) (f.mat i j)

namespace Neutral

section
variable {X : Type} {A : Env X} {J : Type} (Y : Signals K A J)

def Large (s : Input R K) : Prop :=
  (∀ j, s.window.width / 2 ≤ Y.t j) ∧ (∀ j v, (s.flag v).w / 2 ≤ Y.t j)

@[simps] def flagArg (F : Flag R) (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := ∑ k, F.coeff K i k * Y.y j a k
  typed := (Y.typed j).post (fun v => ∑ k, F.coeff K i k * v k)
  m := 0

variable [Fintype J]

def flagTaps (F : Flag R) : Test K A :=
  ∑ j, ∑ i, Test.tap (flagArg Y F j i)
    (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2))

lemma flag_only_taps (F : Flag R) : (flagTaps Y F).Taps := by simp [Test.Taps, flagTaps]

end

def Supply (s : Input R K) {X J : Type} [Finite X] [Nonempty X] [Fintype J]
    {A : Env X} (Y : Signals K A J) (T : Test K A) {κ : ℝ} (hk : 0 < κ)
    (δ : ℝ) (v : FinPlace K) : Prop :=
  ∀ (a : ℝ), 0 < a → a ≤ 1 →
  ∀ (L : ScaledModel v κ) (W : World L.series) (x : W.Val (fun _ => X)),
    W.Sees (((T + Y.taps 0).scale a).read L) x →
    ∀ j τ, L.Feeds W Y.cut ⟨absAut τ, s.window.scale κ hk⟩ (a * (Y.t j + δ))
      (fun i w => ∑ k, s.L (s.slot τ) k * Y.y j (x i w) k)

/-- The product-formula inequality in which the exact taps on `Y` can
be replaced locally by `flagTaps`, and at cold by discounted exact taps.
Such a substitution is available given matching jet readings. -/
def Rule (P : System K) (s : Input R K) : Prop :=
  ∀ {X J : Type} [Finite X] [Nonempty X] [Fintype J] {A : Env X}
    (Y : Signals K A J) (T : Test K A),
  Large Y s → T.Pure →
  ∀ {κ : ℝ} (hk : 0 < κ) {δ : ℝ}, 0 < δ → (∀ᶠ v in cofinite, Supply s Y T hk δ v) →
  ∀ (S H : Finset (FinPlace K)), (∀ v, (s.flag v).w ≠ 0 → v ∈ S) → Disjoint S H →
    ∑ v ∈ S, v.place.weight *
      (P.C.cost (T + Y.taps 0) - (P.W v κ).cost (T + flagTaps Y (s.flag v))) +
    ∑ v ∈ H, v.place.weight *
      (P.C.cost (T + Y.taps 0) - (P.W v κ).cost (T + Y.taps 0)) ≤
    P.C.cost (T + Y.taps (s.window.width/2)) - P.C.cost (T + Y.taps 0) + κ * T.fee

end Neutral
end Erdos364.Relative
