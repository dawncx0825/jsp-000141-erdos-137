import UpReserveBudget
import UpTensorNominal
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

def trend (b : ℝ) (E : Type) [Field E] [NumberField E] (H : ℝ)
    (p : ℕ → P → ℝ) (d : P → ℝ) (k : ℕ) :=
  b + H*(Module.finrank ℚ E * log k) + Calibration.price (p k) d

theorem trend_jump (b : ℝ)
    (hp : ∀ i, p s i - p m i = Module.finrank ℚ E * (log m - log s)) :
    trend b E H p d m - trend b E H p d s =
      (H - (𝔼 i, d i)) * (Module.finrank ℚ E * (log m - log s)) := by
  have h : Calibration.price (p s) d - Calibration.price (p m) d =
      (𝔼 i, d i) * (Module.finrank ℚ E * (log m - log s)) := by
    simp only [Calibration.price, ← expect_sub_distrib,← mul_sub,hp,expect_mul]
  unfold trend
  linarith only [h]

theorem allotment_eq (c : J → Cut) (d₀ : J → ℝ)
    (hs : (∑ j, (c j).J.mass) = scale)
    (hd : (∑ j, (c j).J.mass * d₀ j) = scale * (𝔼 i, d i)) :
    allotment c d₀ β E H s m = scale * Nat.card β *
      ((H - (𝔼 i, d i)) * (Module.finrank ℚ E * (log m - log s))) := by
  unfold allotment
  simp only [← mul_assoc, ← sum_mul,mul_sub, sum_sub_distrib, hs, hd]
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.trend_jump
#print axioms Erdos137.Price.allotment_eq

