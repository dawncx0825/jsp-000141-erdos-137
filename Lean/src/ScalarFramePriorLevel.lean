import ScalarFramePriorJourney
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Profile Real
open scoped Classical BigOperators
noncomputable section
variable {K Q R : Type} [Field K] [NumberField K] [Fintype Q] [Fintype R]
    {n : ℕ} {J : Sector} {B : WindowPrice.System K} {h δ ε : ℝ}

variable {u w : Page K Q n J} {r : R → Query K (Q → Vec K n) J}
  {T d : ℝ} {Z : Type} [Finite Z] [AddCommGroup Z] {m : ℕ} [NeZero m]

def flat (x : Q → Vec K n) (j : Q × Fin n) := x j.1 j.2

def Page.calibration (w : Page K Q n J) (B : WindowPrice.System K)
    (m : ℕ) (d T : ℝ) :=
  B.C.cost (w.marker + tray (w.typed.post flat) 0 d + tray (w.typed.post flat) m T) - w.base

theorem Journey.full [Profiles] [IsGalois ℚ K] (lower : Lower K) (hj : Journey B r u w δ)
    (f : (Q → Vec K n) → Z) (φ : Z →+ (Q × Fin n → ModO K m))
    (hp : Function.Surjective φ) (he : ∀ z i, φ (f z) i = modO m (flat z i))
    (hd : d ≤ T) (hc : Coded f r T)
    (h₀ : J.mass*T*log (Nat.card Z) ≤ u.net B r + ε) :
    J.mass * (d * log (Nat.card Z) +
      (T-d) * (Fintype.card Q*n*Module.finrank ℚ K * log m)) ≤
      w.calibration B m d T + ε + δ := by
  have h₁ := hj.level lower
  unfold Page.net at h₀ h₁
  have h₂ : w.base-ε-δ + J.mass*T*log (Nat.card Z) ≤ B.C.cost (w.marker + outputs r w.typed) :=
    by linarith only [h₀,h₁]
  have hi : Function.Injective (flat (Q:=Q) (K:=K) (n:=n)) :=
    fun _ _ he => funext fun i => funext fun j => congrFun he (i,j)
  have hl := coded_calibration w.typed f r B flat hi φ hp he hd w.marker hc h₂
  rw [Nat.card_fun,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card (α:=Q),
    ModO.card,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hl
  push_cast at hl
  unfold Page.calibration
  linarith only [hl]

end
end Erdos137.Scalar.Frame.Cold.Prior
