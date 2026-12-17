import UpFinalDirect
import UpFinalJointTape
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.PrimeSplit Erdos137.Scalar.Frame.Cold.Prior
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G)
variable [IsGalois ℚ E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
  {v : FinPlace E} {s : ℝ}
variable {hζ V U fee D A}
open Erdos137.FinalOpen Erdos137.Scalar.Frame.Cold.Prior.Carry
namespace Sheet
variable (S : Sheet A G) (F : Group S.B S.e S.H S.f S.J)
    (W : WindowPrice.System E)
    {T : Finset (FinPlace E)} {v₀ : FinPlace E} {I₀ : Type} [Fintype I₀]
    {Z₀ d : ℕ} {C ε : ℝ}
    (K : Pool.Kit T v₀ I₀ Z₀ (batch G) d C ε)
    (a b : S.B.J × I → ℕ)
    {N : ℕ} (hm : ∀ q j, N ∣ varUMod K a b q j)
    {Y : Type} [Finite Y] [Nonempty Y] {A₁ : Env Y}
    (U₁ : Test E A₁) (hU : U₁.Pure)
open Erdos137.FinalStage Erdos137.FinalPlan Erdos137.Scalar.Frame.Polar Erdos137.Calibration

theorem direct_clean :
    assemblySeedClean (S.direct F W K a b hm U₁ hU) 0 =
    pairedTest ((show Test E F.work.env from (S.livePage F).marker) + (show Test E F.work.env from Shadow.rawPrefix S.B F (Stage.start E F.work.env) N ((G:ℝ)^250))) U₁ := by
  have hb : assemblySeedCleanBase (S.direct F W K a b hm U₁ hU) =
      (show Test E F.work.env from (S.livePage F).marker) + (show Test E F.work.env from Shadow.rawPrefix S.B F (Stage.start E F.work.env) N ((G:ℝ)^250)) := by
    change (F.work.aux.pull F.work.env.local_id + 0 +
      (((Track.archive S.track).pull F.work.loc).pull F.work.env.local_id) +
      (show Test E F.work.env from Shadow.rawPrefix S.B F (Stage.start E F.work.env) N ((G:ℝ)^250))) = _
    rw [add_zero, test_pull_id, test_pull_id, add_comm F.work.aux]
    rfl
  unfold assemblySeedClean withSide
  rw [hb]
  exact congrArg₂ (· + ·) rfl (add_zero _)

end Sheet
end
end Erdos137.Price
#print axioms Erdos137.Price.Sheet.direct_clean
