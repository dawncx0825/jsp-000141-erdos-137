import UpPolarJointBase
import UpTensorLaneBill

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
    (c : Fin b → Cut) (Φ : Fin b → ((P → Fin (n+n)) → 𝓞 K) →ₗ[𝓞 K] (X × Y → 𝓞 K))
    (ha : ∀ u j, (A.prod B).Typed (c u).J (datum (m:=(fun _ : P => n+n)) (Φ u) j))
    (D : ℝ) (step : P → Fin (n+n) → ℝ)
    (hc : R.c = fun a => c a.1)
    (hd : R.d = fun a => laneBase (m:=(fun _ : P => n+n)) p t D step a.2)
    (hf : ∀ a : Fin b × OtherWords (m:=(fun _ : P => n+n)) p t, primingForm (m:=(fun _ : P => n+n)) p t M (Φ a.1) a.2 = R.jointMap a)

include hc hd hf in
theorem padded_lane (hm : M p = dual R.Q R.M) :
    laneTest (m:=(fun _ : P => n+n)) p t M c Φ ha (pairedTest S T) D step
      (opposite (fun l : Fin n => R.r (l.val+1)) (R.r 0)) = R.padded S T := by
  unfold laneTest padded rowTest
  refine congrArg (pairedTest S T + ·) (sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_)
  have hx := congrArg (fun f => f a) hc
  have ht := congrArg (fun f => f a) hd
  refine congrArg₂ Test.tap (Tap.ext hx.symm ?_ rfl) (congrArg (· + _) ht.symm)
  dsimp only
  rw [hf a,hm]
  rfl

include hc hd hf in
theorem jointBase_lane (hm : M₀ p = 1) (he : ∀ q, q ≠ p → M q = M₀ q) :
    laneTest (m:=(fun _ : P => n+n)) p t M₀ c Φ ha (pairedTest S T) D step 0 = R.jointBase S T := by
  unfold laneTest jointBase rowTest
  refine congrArg (pairedTest S T + ·) (sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_)
  have hx := congrArg (fun f => f a) hc
  have ht := congrArg (fun f => f a) hd
  refine congrArg₂ Test.tap (Tap.ext hx.symm ?_ rfl) (by simp only [Pi.zero_apply,add_zero]; exact ht.symm)
  have hb : (1 : Matrix (Fin (n+n)) (Fin (n+n)) (𝓞 K)) j = basis j := by
    ext l
    simp [Matrix.one_apply,basis,Pi.single_apply,eq_comm]
  dsimp only
  rw [← lane_unchanged (m:=(fun _ : P => n+n)) p t M M₀ he (Φ a.1) a.2,hf a,hm,hb]
  rfl

end
end Erdos137.Calibration.RowProgram
#print axioms Erdos137.Calibration.RowProgram.padded_lane
#print axioms Erdos137.Calibration.RowProgram.jointBase_lane
