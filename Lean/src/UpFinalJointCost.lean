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

section Cost
variable {K σ X : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles]
  [Finite X] [Nonempty X] {A : Env X} {G r n b : ℕ}
  (p : Fin G) (u₀ : Fin r) (θ : Fin n → Fin r)
  (x : State K σ G r)
local notation "Rws" => OtherWords (m := fun _ : Fin G => r) p u₀
local notation "Wd" => Word (subWidth r p n)
local notation "ρ" => subLift p θ
local notation "λs" => subLanes (n_sub := n) p u₀

theorem pack_sub_cost [Nonempty (Word (subWidth r p n))]
    (Y : (Fin G → Fin r) → Type) [∀ q, Fintype (Y q)] [∀ q, Nonempty (Y q)]
    (B : ∀ q, Env (Y q)) (t : ∀ q, Test K (B q)) (c : Fin b → Cut)
    (out : Fin b → ∀ q, Y q → 𝓞 K)
    (hΦ : ∀ u w, (Env.pi fun w : Wd => B (ρ w)).Typed (c u).J
      (datum (m := subWidth r p n) (subForm (fun w => Y (ρ w)) (fun w => out u (ρ w))) w))
    (idx : Rws × Fin n → Fin G → Fin r) (hidx : (fun d => ρ (λs d)) = idx)
    (e : X ≃ ∀ d, Y (idx d)) (he : A.IsIso (Env.pi fun d => B (idx d)) e)
    (T : Test K A) (hT : T = (testPi (A := fun d => B (idx d)) fun d => t (idx d)).pull he.local)
    (f : Fin b × Rws → Fin n → X → 𝓞 K) (hf : ∀ i j, A.Typed (c i.1).I (f i j))
    (hval : ∀ u g j y, f (u,g) j y = ∑ h : Rws,
      (∏ v ∈ Finset.univ.erase p, x.mat v (g.1 v) (h.1 v)) * out u (idx (h,j)) (e y (h,j)))
    (W : WindowPrice.System K) (D z : ℝ) :
    W.C.cost (T + rowTest (fun i : Fin b × Rws => c i.1) f hf
        (fun i _ => laneBase (m := fun _ : Fin G => r) p u₀ D x.step i.2 + z)) =
    W.C.cost (pack (subFactors p x) c
      (fun u => subForm (fun w : Wd => Y (ρ w)) (fun w => out u (ρ w))) hΦ
      (testPi (A := fun w : Wd => B (ρ w)) fun w => t (ρ w))
      (Varying.depth (D+z) (subStep (n_sub := n) p x.step))) := by
  subst idx
  let re := Equiv.piCongrLeft (fun w : Wd => Y (ρ w)) λs
  have hiso : A.IsIso (Env.pi fun w : Wd => B (ρ w)) (e.trans re) := by
    refine he.trans ?_
    intro I y y'
    constructor
    · intro h w
      obtain ⟨d, rfl⟩ := λs.surjective w
      unfold re
      rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
      exact h d
    · intro h d
      have hw := h (λs d)
      unfold re at hw
      rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply] at hw
      exact hw
  rw [← W.C_transfer.cost_iso hiso, hT]
  refine congrArg W.C.cost ?_
  unfold Calibration.pack Calibration.batch rowTest
  rw [map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold testPi
    rw [map_sum, map_sum, ← λs.sum_comp]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [test_pull_pull, test_pull_pull]
    refine test_pull_congr _ _ ?_ (t (ρ (λs d)))
    funext y
    simp only [Function.comp_apply, Equiv.trans_apply, re, Equiv.piCongrLeft_apply_apply]
  · rw [Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← λs.sum_comp, Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Test.tap, Test.pull_run, Cmd.pull, Tap.pull]
    rw [subDepth_subLanes]
    refine congrArg₂ Test.run (congrArg Cmd.tap (Tap.ext rfl (funext fun y => ?_) rfl)) (by unfold laneBase; ring)
    simp only [Function.comp_apply, Equiv.trans_apply, wordForm_subForm_subLanes, hval, re,
      Equiv.piCongrLeft_apply_apply]

end Cost

theorem lin_half {K σ X : Type} [Field K] [NumberField K] {n G : ℕ}
    (p : Fin G) (u₀ : Fin (n+n)) (x : State K σ G (n+n))
    (a : OtherWords (m := fun _ : Fin G => n+n) p u₀ × Fin n → X → 𝓞 K)
    (g : OtherWords (m := fun _ : Fin G => n+n) p u₀) (j : Fin n) (y : X) :
    Trial.lin a (halfCoeffs p u₀ x.mat g (basis j)) y =
    ∑ h : OtherWords (m := fun _ : Fin G => n+n) p u₀,
      (∏ v ∈ Finset.univ.erase p, x.mat v (g.1 v) (h.1 v)) * a (h,j) y := by
  simp only [Trial.lin, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [halfCoeffs, basis]
  · intro j' _ hj; simp [halfCoeffs, basis, hj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

end
end Erdos137.FinalPlan
