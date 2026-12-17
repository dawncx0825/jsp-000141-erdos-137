import PricePriorApplied
import PricePanelMass
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X Z : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Finite Z] [Nonempty Z] {A : Env X} {B : Env Z}
  {J β : Type} [Fintype J] [Fintype β] {c : J → Cut} {z : J → Z → β → 𝓞 E}

def prefixGap (W : WindowPrice.System E) (v : FinPlace E) (κ scale : ℝ)
    (T₂ : Test E B) (hz : ∀ j, B.Typed (c j).I (z j)) (d₀ : J → ℝ)
    (H : ℝ) (s N₁ : ℕ) :=
  let ℓ := ∑ u, (c u).J.mass * ((H-d₀ u) *
    (Nat.card β * (Module.finrank ℚ E * (log N₁ - log s))))
  let shortfall := ℓ - ((W.W v κ).cost (T₂ + ∑ j, stamp (hz j) H N₁) - (W.W v κ).cost T₂)
  (W.C.cost T₂ - (W.W v κ).cost T₂ + shortfall) / scale

def coldGap (W : WindowPrice.System E) (scale : ℝ) (T₂ : Test E B)
    (Y : Test E (A.prod B)) (cold panel : ℝ) :=
  (W.C.cost Y - cold - W.C.cost T₂)/scale - panel

theorem split_gap {b c y w η l gain panel h k z z' : ℝ} (hb : 0 < b)
    (hp : h - η ≤ (y-w)/b)
    (hl : y-w+(z'-z)-l+b*gain-(y-c-z-b*panel) ≤ k) :
    h + gain - η - (z-z'+l)/b - ((y-c-z)/b-panel) ≤ k/b := by
  rw [le_div_iff₀ hb] at hp ⊢
  field_simp
  linarith only [hp,hl]
end
end Erdos137.Price
#print axioms Erdos137.Price.split_gap
