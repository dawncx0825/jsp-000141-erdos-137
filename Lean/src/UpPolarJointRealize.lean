import UpPolarJointLane
import UpTensorLaneRealize

namespace Erdos137.Calibration.RowProgram
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open scoped Classical BigOperators
noncomputable section

variable {K X Y : Type} [Field K] [NumberField K] [Fintype X] [Nonempty X] {A : Env X}
    [Fintype Y] [Nonempty Y] {B : Env Y} {n b : ℕ}
    {P : Type} [Fintype P] [DecidableEq P] (p : P) (t : Fin (n+n))
variable (R : RowProgram K A B n (Fin b × OtherWords (m:=(fun _ : P => n+n)) p t)) (S : Test K A) (T : Test K B)
    (M M₀ : P → Matrix (Fin (n+n)) (Fin (n+n)) (𝓞 K))
    (c : Fin b → Cut)
    (D : ℝ) (step : P → Fin (n+n) → ℝ)
    (hc : R.c = fun a => c a.1)
    (hd : R.d = fun a => laneBase (m:=(fun _ : P => n+n)) p t D step a.2)

include hc hd in
theorem realize_joint (hm : M p = dual R.Q R.M) (h₀ : M₀ p = 1)
    (hu : ∀ q, IsUnit (M₀ q)) (he : ∀ q, q ≠ p → M q = M₀ q) :
    ∃ (F : Fin b → ((P → Fin (n+n)) → 𝓞 K) →ₗ[𝓞 K] (X × Y → 𝓞 K))
      (hF : ∀ u j, (A.prod B).Typed (c u).J (datum (m:=fun _ : P => n+n) (F u) j)),
    (∀ u g, primingForm (m:=fun _ : P => n+n) p t M (F u) g = R.jointMap (u,g)) ∧
    ∀ (S : Test K A) (T : Test K B),
    laneTest (m:=fun _ : P => n+n) p t M c F hF (pairedTest S T) D step
      (opposite (fun l : Fin n => R.r (l.val+1)) (R.r 0)) = R.padded S T ∧
    laneTest (m:=fun _ : P => n+n) p t M₀ c F hF (pairedTest S T) D step 0 = R.jointBase S T := by
  have htyped (u : Fin b) (g : OtherWords (m:=fun _ : P => n+n) p t) (a) :
      (A.prod B).Typed (c u).J (R.jointMap (u,g) a) := by
    have h := R.joint_typed (u,g) a
    rw [hc] at h
    exact h
  choose F hF hG using fun u =>
    realize_lanes (m:=fun _ : P => n+n) p t M₀ (fun g => R.jointMap (u,g)) h₀ hu (htyped u)
  have h' (a : Fin b × OtherWords (m:=fun _ : P => n+n) p t) :
      primingForm (m:=fun _ : P => n+n) p t M (F a.1) a.2 = R.jointMap a :=
    (lane_unchanged (m:=fun _ : P => n+n) p t M M₀ he (F a.1) a.2).trans (hG a.1 a.2)
  refine ⟨F,fun u j => hF u (Pi.single j 1),fun u g => h' (u,g),fun S T => ⟨?_,?_⟩⟩
  · exact padded_lane p t R S T M c F _ D step hc hd h' hm
  · exact jointBase_lane p t R S T M M₀ c F _ D step hc hd h' h₀ he

end
end Erdos137.Calibration.RowProgram
#print axioms Erdos137.Calibration.RowProgram.realize_joint
