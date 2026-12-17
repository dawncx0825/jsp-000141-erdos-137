import ScalarFrameCarryReceipt
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets Profile
open scoped Classical BigOperators
noncomputable section
variable {K Q X P Z : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype Z] [Fintype Q] {A : Env X}
  {n d : ℕ} {J : Sector} {weight : P → ℝ} {I : P → Fin n → Sector}
  {T : Finset P} {H : Q → ℝ} {e ℓ ht : ℝ}
  {x : Q → P → X → Vec K n}

open Real (log)
variable {D : Type} [Fintype D] {B : WindowPrice.System K}
    {u w : Page K Q n J} {r : D → Query K (Q → Vec K n) J}
    {Y : Type} [Finite Y] [AddCommGroup Y] {m : ℕ} [NeZero m] {a b α β : ℝ}

theorem Route.from_carry [Profiles] [Bose] [Degree.SegreTheory] [IsGalois ℚ K]
    (lower : Lower K) (hj : Route B r u w a)
    (f : (Q → Vec K n) → Y) (φ : Y →+ (Q × Fin n → ModO K m))
    (hp : Function.Surjective φ) (he : ∀ z i, φ (f z) i = modO m (flat z i))
    (hd : α ≤ β) (hc : Coded f r β)
    (red : Carry.Opening B (u.marker + outputs r u.typed)
      (u.base + J.mass*β*log (Nat.card Y) - b)) :
    J.mass * (α * log (Nat.card Y) +
      (β-α) * (Fintype.card Q*n*Module.finrank ℚ K * log m)) ≤
      w.calibration B m α β + b + a := by
  refine hj.full lower f φ hp he hd hc ?_
  unfold Page.net
  linarith only [red.price]

theorem Route.prefix [Profiles] [IsGalois ℚ K] (lower : Lower K) (hj : Route B r u w a)
    (f : (Q → Vec K n) → Y) (φ : Y →+ (Q × Fin n → ModO K m))
    (hp : Function.Surjective φ) (he : ∀ z i, φ (f z) i = modO m (flat z i))
    (hd : 0 ≤ β) (hc : Coded f r β)
    (h₀ : J.mass*β*log (Nat.card Y) ≤ u.net B r + b) :
    w.base + J.mass * (β * (Fintype.card Q*n*Module.finrank ℚ K * log m)) ≤
      B.C.cost (w.marker + tray (w.typed.post flat) m β) + b + a := by
  obtain ⟨δ,hδ,h⟩ := hj
  exact (hδ.prefix lower f φ hp he hd hc h₀).trans (by gcongr)

end
end Erdos137.Scalar.Frame.Cold.Prior
