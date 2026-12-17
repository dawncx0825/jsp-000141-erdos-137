import UpFinalJointData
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

theorem split_testPi {K G I X Y : Type} [Field K] [NumberField K] [Fintype G] [Fintype I]
    {n : ℕ} (e : G × (Fin n ⊕ Fin n) ≃ I)
    {D : I → Type} [∀ a, Finite (D a)] (A : ∀ i, Env (D i))
    (E : X ≃ ∀ d : G × Fin n, D (e (d.1, .inl d.2)))
    (F : Y ≃ ∀ d : G × Fin n, D (e (d.1, .inr d.2)))
    {L : Env X} {R : Env Y}
    (hl : L.IsIso (Env.pi fun d : G × Fin n => A (e (d.1,.inl d.2))) E)
    (hr : R.IsIso (Env.pi fun d : G × Fin n => A (e (d.1,.inr d.2))) F)
    (hs : (L.prod R).Local (Env.pi A) (splitBox e E F))
    (t : ∀ i, Test K (A i)) :
    pairedTest
      ((testPi (A := fun d : G × Fin n => A (e (d.1,.inl d.2))) fun d => t (e (d.1,.inl d.2))).pull hl.local)
      ((testPi (A := fun d : G × Fin n => A (e (d.1,.inr d.2))) fun d => t (e (d.1,.inr d.2))).pull hr.local) =
    (testPi t).pull hs := by
  unfold pairedTest testPi
  simp only [map_add, map_sum]
  rw [← Equiv.sum_comp (splitIndex e) (fun a => ((t a).pull (localPi A a)).pull hs), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · simp only [test_pull_pull]
    exact test_pull_congr _ _ (funext fun x => (splitBox_left e E F x i).symm) _
  · simp only [test_pull_pull]
    exact test_pull_congr _ _ (funext fun x => (splitBox_right e E F x j).symm) _

theorem congr_testPi {K I : Type} [Field K] [NumberField K] [Fintype I]
    {X Y : I → Type} [∀ i, Finite (X i)] [∀ i, Finite (Y i)]
    {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
    (e : ∀ i, X i ≃ Y i) (he : ∀ i, (A i).IsIso (B i) (e i))
    (t : ∀ i, Test K (B i)) :
    testPi (A := A) (fun i => (t i).pull (he i).local) =
      (testPi t).pull (isIso_piCongrRight e he).local := by
  unfold testPi
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [test_pull_pull, test_pull_pull]
  exact test_pull_congr _ _ rfl _

theorem unsplit_testPi {K G I X Y : Type} [Field K] [NumberField K] [Fintype G] [Fintype I]
    {n : ℕ} (e : G × (Fin n ⊕ Fin n) ≃ I)
    {D : I → Type} [∀ a, Finite (D a)] (A : ∀ i, Env (D i))
    (E : X ≃ ∀ d : G × Fin n, D (e (d.1, .inl d.2)))
    (F : Y ≃ ∀ d : G × Fin n, D (e (d.1, .inr d.2)))
    {L : Env X} {R : Env Y}
    (hl : L.IsIso (Env.pi fun d : G × Fin n => A (e (d.1,.inl d.2))) E)
    (hr : R.IsIso (Env.pi fun d : G × Fin n => A (e (d.1,.inr d.2))) F)
    (hs : (Env.pi A).Local (L.prod R) (splitBox e E F).symm)
    (t : ∀ i, Test K (A i)) :
    testPi t =
    (pairedTest
      ((testPi (A := fun d : G × Fin n => A (e (d.1,.inl d.2))) fun d => t (e (d.1,.inl d.2))).pull hl.local)
      ((testPi (A := fun d : G × Fin n => A (e (d.1,.inr d.2))) fun d => t (e (d.1,.inr d.2))).pull hr.local)).pull hs := by
  refine testPi_eq_pairedTest_pull (E := A) (splitIndex e) E F hl hr t _ hs ?_ ?_
  · intro x d
    have h := splitBox_left e E F ((splitBox e E F).symm x) d
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  · intro x d
    have h := splitBox_right e E F ((splitBox e E F).symm x) d
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

end
end Erdos137.FinalPlan
