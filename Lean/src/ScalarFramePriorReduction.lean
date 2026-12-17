import ScalarFramePriorCeiling
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Profile Real
open scoped Classical BigOperators
noncomputable section
variable {K Q R : Type} [Field K] [NumberField K] [Fintype Q] [Fintype R]
    {n : ℕ} {J : Sector} {B : WindowPrice.System K} {h δ ε : ℝ}

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {Z X : Type} [Finite X] [Nonempty X]
    {A : Env X}

structure Reduction (S : Read L.series (fun _ => A)) where
  field : Forest L A
  actual : Ramp L.series A
  pure : Ramp L.series A
  shift : ℝ
  pos : 0 ≤ shift
  s : ℝ
  start : field.observations.raise shift ≤ pure.read 0
  finish : actual.read 0 ≤ S.raise shift
  carry : pure.read s ≤ actual.read s
  upper : ScheduleCost (actual.read (2*s)) shift
  reverse : ScheduleCost (pure.read (-s)) shift

namespace Reduction
variable {S : Read L.series (fun _ => A)} (g : Reduction S)
def estimate := 4*g.field.low - 2*g.reverse.total - g.upper.total

theorem reduced (sat : Segre.Saturated L.series) :
    Asymptotic.const L.U g.estimate ≤ S.cost := by
  refine unshifted g.actual g.pure (s:=g.s) (c:=0) g.field.observations S g.pos g.carry
    (g.upper.ceiling g.pos ?_) (g.reverse.ceiling g.pos ?_) g.start g.finish (g.field.bound sat)
  · simp
  · simp
end Reduction

variable [Profiles] [Bose] [Degree.SegreTheory]

theorem raw_estimate (B : WindowPrice.System K) (S : Test K A) {a : ℝ}
    (h : ∀ L : ScaledModel B.v₀ 0, ∃ g : Reduction (S.read L), a ≤ g.estimate) :
    a ≤ B.C.cost S := by
  refine B.C_transfer'.le (.const _) (.cost _) ?_
  rintro ⟨L,hL⟩
  change a ≤ L.testPrice.cost S
  rw [← Asymptotic.const_le (u:=L.U),L.const_testPrice]
  obtain ⟨g,hg⟩ := h L
  exact (Asymptotic.const_le.mpr hg).trans (g.reduced (Segre.saturated B L hL))

variable [IsGalois ℚ K] [AddCommGroup Z] [Finite Z]
  {u w : Page K Q n J} {r : R → Query K (Q → Vec K n) J}
  {T d : ℝ} {m : ℕ} [NeZero m]

theorem Journey.mixed_full (lower : Lower K) (hj : Journey B r u w δ)
    (f : (Q → Vec K n) → Z) (φ : Z →+ (Q × Fin n → ModO K m))
    (hp : Function.Surjective φ) (he : ∀ z i, φ (f z) i = modO m (flat z i))
    (hd : d ≤ T) (hc : Coded f r T)
    (red : ∀ L : ScaledModel B.v₀ 0, ∃ g : Reduction ((u.marker + outputs r u.typed).read L),
      u.base + J.mass*T*log (Nat.card Z) - ε ≤ g.estimate) :
    J.mass * (d * log (Nat.card Z) +
      (T-d) * (Fintype.card Q*n*Module.finrank ℚ K * log m)) ≤
      w.calibration B m d T + ε + δ := by
  refine hj.full lower f φ hp he hd hc ?_
  have hb := raw_estimate B _ red
  unfold Page.net
  linarith only [hb]

end
end Erdos137.Scalar.Frame.Cold.Prior
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Journey.mixed_full
