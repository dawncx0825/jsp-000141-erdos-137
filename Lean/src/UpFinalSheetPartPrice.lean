import UpFinalJointTape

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

private theorem joint_bose : Bose := by
  have := Cone.costs
  exact bose

private theorem joint_segre : Degree.SegreTheory := by
  have := Cone.costs
  exact Degree.segreTheory

attribute [local instance] joint_bose joint_segre

section
variable {K Q' ι₀ P Z : Type} [Field K] [NumberField K] [Fintype Q']
    [Fintype ι₀] [Fintype Z] {S₀ : ι₀ → Sector} {t_top e H₀ : ℝ} {b d : ℕ}
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Q' → Tape K ι₀ S₀ t_top)
    (F₀ : Q' → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)

theorem sliceMarkers :
    (slicePage u F₀ hs₀).marker =
      testPi (A := fun q => (detTapeFleet (u q) (F₀ q) hs₀).work.env)
        (fun q => coordMarkerTest (u q) (F₀ q) hs₀) := by
  change (testPi fun q => (u q).marks).pull (sliceFleet u F₀ hs₀).work.loc +
    (sliceFleet u F₀ hs₀).work.aux = _
  have hm1 : ((testPi fun q => (u q).marks).pull (sliceFleet u F₀ hs₀).work.loc) =
      testPi (A := fun q => (detTapeFleet (u q) (F₀ q) hs₀).work.env)
        (fun q => (u q).marks.pull (detTapeFleet (u q) (F₀ q) hs₀).work.loc) := by
    unfold testPi
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact (test_pull_pull (localPi (fun q' => (u q').A) q)
        (sliceFleet u F₀ hs₀).work.loc _).trans
      ((test_pull_congr _ _ rfl _).trans
        (test_pull_pull (detTapeFleet (u q) (F₀ q) hs₀).work.loc
          (localPi (fun q' => (detTapeFleet (u q') (F₀ q') hs₀).work.env) q) _).symm)
  rw [hm1]
  exact testPi_add _ (fun q => (detTapeFleet (u q) (F₀ q) hs₀).work.aux)

theorem sliceBase :
    (slicePage u F₀ hs₀).base = ∑ q, coordBase (u q) (F₀ q) hs₀ := by
  unfold coordBase
  rw [Finset.sum_add_distrib]
  rfl

def coordVar {K ι₀ P Z : Type} [Field K] [NumberField K] [Fintype ι₀] [Fintype Z]
    {S₀ : ι₀ → Sector} {t_top e H₀ : ℝ} {b d : ℕ}
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι₀ S₀ t_top)
    (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (W : WindowPrice.System K) (m : Fin b → ℕ) (h : ℝ) :=
  (page (detTapeFleet u F hs) u.marks (Alphabet.capacity S₀ u.key u.bands u.top)).net
    W (Context.ask K PUnit.{1} b J m h)

theorem slicePrice (W : WindowPrice.System K) (m : Q' → Fin b → ℕ) (h : ℝ) :
    (slicePage u F₀ hs₀).net W (varAsk K Q' b J m h) =
      ∑ j, coordVar (u j) (F₀ j) hs₀ W (m j) h := by
  have ho :
      outputs (varAsk K Q' b J m h) (slicePage u F₀ hs₀).typed =
      testPi (A := fun q => (detTapeFleet (u q) (F₀ q) hs₀).work.env)
        (fun q => outputs (Context.ask K PUnit.{1} b J (m q) h)
          (vector_typed (detTapeFleet (u q) (F₀ q) hs₀))) := by
    simp only [outputs, Fintype.sum_prod_type, testPi, Finset.univ_unique, Finset.sum_singleton,
      map_sum, Test.tap, Test.pull_run, Cmd.pull, Tap.pull]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun z => Test.run (.tap z) h) (Tap.ext rfl rfl rfl)
  unfold coordVar Page.net
  erw [sliceMarkers, ho, testPi_add, sliceBase, Erdos137.FinalOpen.cost_testPi, Finset.sum_sub_distrib]
  rfl

end

end
end Erdos137.FinalPlan
#print axioms Erdos137.FinalPlan.slicePrice
