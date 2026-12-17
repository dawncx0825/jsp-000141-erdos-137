import UpFinalJointSub
set_option autoImplicit false

namespace Erdos137.FinalPlan

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlanBox Erdos137.FinalClose Erdos137.FinalStage
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Erdos137.Relative.Joint.allProfiles
attribute [local instance] Erdos137.Calibration.pageFintype

theorem cost_plain_subForm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {G b : ℕ} {m : Fin G → ℕ} [Nonempty (Word m)]
    {Y : Word m → Type} [∀ w, Fintype (Y w)] [∀ w, Nonempty (Y w)] [Fintype (∀ w, Y w)]
    (A : ∀ w, Env (Y w)) (T : ∀ w, Test K (A w)) (J : Sector)
    (out : Fin b → ∀ w, Y w → 𝓞 K)
    (typed : ∀ u w, (A w).Typed J (out u w))
    (hΦ : ∀ u w, (Env.pi A).Typed (Cut.full J).J (datum (m := m) (subForm Y (out u)) w))
    (W : WindowPrice.System K) (t : ℝ) :
    W.C.cost (plain (m := m) (fun _ => Cut.full J) (fun u => subForm Y (out u)) hΦ (testPi T) t) =
      ∑ w, W.C.cost (T w + ∑ u, Test.tap ⟨Cut.full J, out u w, typed u w, 0⟩ t) := by
  let M : ∀ w, Test K (A w) := fun w => ∑ u, Test.tap ⟨Cut.full J, out u w, typed u w, 0⟩ t
  have heq : plain (m := m) (fun _ => Cut.full J) (fun u => subForm Y (out u)) hΦ (testPi T) t =
      testPi (A := A) (fun w => T w + M w) := by
    rw [← testPi_add T M]
    unfold plain Calibration.batch
    refine congrArg (testPi T + ·) ?_
    simp only [testPi, M, map_sum, Test.tap, Test.pull_run, Cmd.pull, Tap.pull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
    exact congrArg (fun z => Test.run (.tap z) t)
      (Tap.ext rfl (datum_subForm (m := m) Y (out u) w) rfl)
  rw [heq]
  exact W.C_transfer.cost_pi (A := A) (fun w => T w + M w)

theorem mean_plain_subForm {ι : Type} [Fintype ι] [Nonempty ι]
    (cost base rate : ι → ℝ) (b j c t : ℝ) (hb : 0 < b) (hj : 0 < j) :
    (∑ w, cost w) / (b * (Fintype.card ι : ℝ) * j) -
        ((∑ w, base w) / (b * (Fintype.card ι : ℝ) * j) + c) - t * (𝔼 w, rate w) =
      𝔼 w, ((cost w - base w) / (b * j) - c - t * rate w) := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

end
end Erdos137.FinalPlan
