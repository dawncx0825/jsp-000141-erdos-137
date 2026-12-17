import UpFinalJointMid
import UpFinalJointSub
import UpFinalJointParams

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

theorem rate_sub_one {K α β σ : Type} [Field K] [NumberField K] {G n : ℕ}
    (C : Menu K α β σ G n) (a : History G σ) {m : Fin G → ℕ}
    (f : ∀ p, Fin (m p) → Fin n) (M : ∀ q, Factor K (m q))
    (p : Fin G) (hm : M p = 1) (j : Fin (m p)) :
    let R : Ledger K (Fin G) α β m :=
      { C.R with q := fun u s i => (C.ledger a).q u s (f (C.R.pos u) i) }
    let S : (K →+* ℂ) → ∀ q, Fin (m q) → ℝ := fun τ q i => C.scale a τ q (f q i)
    localRate M R C.N S p j = ∑ τ, C.weight τ p (f p j) := by
  intro R S
  have hjet : localJet M R C.N p j = C.credit a p (f p j) := by
    unfold localJet Menu.credit
    refine sum_congr rfl fun u hu => ?_
    by_cases h : C.R.pos u = p
    · subst p
      simp only [R,dite_true,ite_true,Fin.cast_refl]
      refine sum_congr rfl fun s hs => ?_
      rw [hm]
      exact congrArg (· * (C.R.D u s).len)
        (pivot_one (K:=K) _ C.N (fun i => C.order a u hu s hs (f (C.R.pos u) i)) j)
    simp [R,h]
  have hg (τ : K →+* ℂ) : gamma M S τ p j = Real.log (S τ p j) := by
    exact gamma_one (fun _ : Fin G => M p) (fun τ' _ => S τ' p) τ p hm
      (fun i => C.scale_pos a τ p (f p i)) j
  unfold localRate
  rw [hjet]
  simp_rw [hg]
  simp only [S, Menu.scale,Real.log_exp]
  rw [sum_add_distrib,sum_const,card_univ,Embeddings.card,nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'),add_sub_cancel_right]

end
end Erdos137.FinalPlan
#print axioms Erdos137.FinalPlan.rate_sub_one
