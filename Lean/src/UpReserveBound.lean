import UpReserveTrend
import UpReserveFoot
import UpReserveMean
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X Z : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Finite Z] [Nonempty Z] {A : Env X} {B : Env Z}
  {J β : Type} [Fintype J] [Fintype β] {c : J → Cut} {z : J → Z → β → 𝓞 E}


variable (W : WindowPrice.System E) (v : FinPlace E) {κ scale : ℝ}
    (T : Test E B) (hz : ∀ j, B.Typed (c j).I (z j)) (d₀ : J → ℝ)
    (H : ℝ) (s m : ℕ)

open Erdos137.Calibration

variable {P : Type} [Fintype P] [Nonempty P] (p : ℕ → P → ℝ) (d : P → ℝ)
    (b : ℝ)

def residualCost (scale : ℝ) (m : ℕ) :=
  W.C.cost (T + footing hz d₀ H m) / scale - Nat.card β * trend b E H p d m

theorem prefix_increment (hr : 0 < scale)
    (hsm : s ∣ m) (hp : ∀ i, p s i - p m i = Module.finrank ℚ E * (log m - log s))
    (hs : (∑ j, (c j).J.mass) = scale)
    (hd : (∑ j, (c j).J.mass * d₀ j) = scale * (𝔼 i, d i)) :
    (W.C.cost (T + footing hz d₀ H s) + allotment c d₀ β E H s m -
      W.C.cost (advance (T + footing hz d₀ H s) hz H m)) / scale =
      residualCost W T hz d₀ H p d b scale s - residualCost W T hz d₀ H p d b scale m := by
  rw [advance_cost W T hz d₀ H s m hsm,allotment_eq H s m d c d₀ hs hd,
    ← trend_jump H s m p d b hp]
  unfold residualCost
  field_simp
  ring

variable {L a : ℕ} [NeZero L] {D τ : ℝ}

theorem prefix_reserve (U : Finset (FinPlace E)) (ha : a ≤ L) (hk : 0 < κ)
    (hr : 0 < scale) (ht : T.Pure) (hf : κ * T.fee ≤ τ * scale)
    (r : ℕ → ℕ) (hsm : ∀ i, r i ∣ r (i+a))
    (hp : ∀ s m j, p s j - p m j = Module.finrank ℚ E * (log m - log s))
    (hs : (∑ j, (c j).J.mass) = scale)
    (hd : (∑ j, (c j).J.mass * d₀ j) = scale * (𝔼 i, d i))
    (hδ : ∀ i < L+a, |residualCost W T hz d₀ H p d b scale (r i)| ≤ D) :
    (𝔼 i : Fin L, ∑ v ∈ U, v.place.weight *
      prefixGap W v κ scale (T + footing hz d₀ H (r i)) hz d₀ H (r i) (r (i.val+a))) ≤
        2 * a * ((∑ v ∈ U, v.place.weight) * D) / L + τ := by
  refine prefix_mean U ha _ hδ _ fun i => ?_
  have h := footing_taps hz d₀ H (r i)
  refine prefix_step W _ hz d₀ H _ _ hk hr ((Test.all_add ..).mpr ⟨ht,h.pure⟩) U
    (prefix_increment W T hz d₀ H _ _ p d b hr (hsm i) (hp _ _) hs hd).le ?_
  rwa [map_add,h.fee,add_zero]

end
end Erdos137.Price
#print axioms Erdos137.Price.prefix_reserve
