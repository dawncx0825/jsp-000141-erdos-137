import ScalarFramePriorLevel
import ScalarFramePriorRing
import ScalarFramePriorPlace
import ScalarFramePriorRamp
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Profile Real
open scoped Classical BigOperators
noncomputable section
variable {K Q R : Type} [Field K] [NumberField K] [Fintype Q] [Fintype R]
    {n : ℕ} {J : Sector} {B : WindowPrice.System K} {h δ ε : ℝ}

variable [Profiles] [Bose] [Degree.SegreTheory] [IsGalois ℚ K]
  {u w : Page K Q n J} {r : R → Query K (Q → Vec K n) J}
  {T d : ℝ} {F : Type} [Field F] [Finite F] {m : ℕ} [NeZero m] {k : ℕ}

theorem Journey.field_full (lower : Lower K) (hj : Journey B r u w δ)
    (f : (Q → Vec K n) → Fin k → F)
    (φ : (Fin k → F) →+ (Q × Fin n → ModO K m))
    (hp : Function.Surjective φ) (he : ∀ z i, φ (f z) i = modO m (flat z i))
    (hd : d ≤ T) (hc : Coded f r T)
    (tree : ∀ L : ScaledModel B.v₀ 0,
      RingTree L F (u.marker.read L) (f ∘ u.value) J T u.base ε)
    (hfull : ∀ L : ScaledModel B.v₀ 0,
      named u.env (f ∘ u.value) T ≤ (outputs r u.typed).read L) :
    J.mass * (d * log (Nat.card (Fin k → F)) +
      (T-d) * (Fintype.card Q*n*Module.finrank ℚ K * log m)) ≤
      w.calibration B m d T + ε + δ := by
  refine hj.full lower f φ hp he hd hc ?_
  have hb := field_price B u.marker (u.marker + outputs r u.typed) tree
    (fun L => by rw [Test.read_add]; exact sup_le_sup le_rfl (hfull L))
  unfold Page.net
  unfold mass at hb
  linarith only [hb]

end
end Erdos137.Scalar.Frame.Cold.Prior
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Journey.field_full
#print axioms Erdos137.Scalar.Frame.Cold.Prior.gradient
