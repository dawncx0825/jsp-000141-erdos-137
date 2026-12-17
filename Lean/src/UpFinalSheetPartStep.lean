import UpFinalSheetPartPrice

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
theorem var_step {K ι₀ P Z σ : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [Fintype ι₀] [Fintype Z] {G n b d : ℕ} [NeZero b]
    {S₀ : ι₀ → Sector} {t_top e H₀ H_low top ϵ : ℝ}
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (W : WindowPrice.System K)
    (ht₀ : 0 ≤ t_top) (htop : 0 ≤ top) (hHlow_nn : 0 ≤ H_low) (hHlow_le : H_low ≤ H₀)
    (hu : top ≤ levelTop H_low d)
    (hv : ∀ l ∈ T, ∀ k', weight l = 1 / (2 : ℝ) ^ k' → levelTop H_low k' ≤ t_top)
    (m_val : Fin b → ℕ)
    (hcop : ∀ r s' i' j, legal (passes r s' i') (m_val j))
    (hstep : ∀ (p_site : Fin G) (a : History G σ), Filled p_site.val a →
      ∀ s' q, total F₀ (coordTape init₀ passes a q) (passes p_site s' (q p_site)) ≤
        ϵ * ((b : ℝ) * J.mass))
    (hϵ : 0 ≤ ϵ) (hJ : 0 ≤ J.mass) (q : Fin G → Fin n)
    {i : ℕ} (hi : i ≤ G) {a : History G σ} (ha : Filled i a) :
    coordVar (init₀ q) F₀ hs₀ W m_val top - (i : ℝ) * (ϵ * ((b : ℝ) * J.mass)) ≤
      coordVar (coordTape init₀ passes a q) F₀ hs₀ W m_val top := by
  let rQ := varAsk K PUnit.{1} b J (fun _ => m_val) top
  have hnet_eq (u : Tape K ι₀ S₀ t_top) :
      (slicePage (fun _ : PUnit.{1} => u) (fun _ => F₀) hs₀).net W rQ =
        coordVar u F₀ hs₀ W m_val top := by
    unfold rQ
    rw [slicePrice, Finset.univ_unique, Finset.sum_singleton]
  rw [← hnet_eq (init₀ q), ← hnet_eq (coordTape init₀ passes a q)]
  induction i generalizing a with
  | zero =>
    have he : a = fun _ => none := funext fun r => (ha r).mpr (Nat.zero_le _)
    subst he; simp [coordTape_empty]
  | succ i ih =>
    let p_s : Fin G := ⟨i, hi⟩
    obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists.mp (fun h => Nat.not_succ_le_self i ((ha p_s).mp h))
    let a' := Function.update a p_s none
    have hf : Filled i a' := fun r => by
      by_cases h : r = p_s
      · subst r; simp [a', p_s]
      · have hn : r.val ≠ i := fun hh => h (Fin.ext hh)
        simp only [a', Function.update_of_ne h, ha r]; omega
    have he : Function.update a' p_s (some s') = a := by simp [a', ← hs']
    rw [← he]
    have hupd : coordTape init₀ passes (Function.update a' p_s (some s')) q =
        Output.play (coordTape init₀ passes a' q) (passes p_s s' (q p_s)) :=
      coordTape_update init₀ passes hf s' q
    rw [hupd]
    have hst : (slicePage (fun _ : PUnit.{1} => coordTape init₀ passes a' q) (fun _ => F₀) hs₀).net W rQ ≤
        (slicePage (fun _ : PUnit.{1} => Output.play (coordTape init₀ passes a' q) (passes p_s s' (q p_s)))
          (fun _ => F₀) hs₀).net W rQ + ϵ * ((b : ℝ) * J.mass) := by
      · have hpl := slice_play_net_le_lower (fun _ : PUnit.{1} => coordTape init₀ passes a' q)
          (passes p_s s' (q p_s)) (fun _ => F₀) hs₀ W rQ ht₀ hHlow_nn hHlow_le hu hv
          (fun j => hcop p_s s' (q p_s) j.2)
          (fun _ => le_rfl)
        simp only [Finset.univ_unique, Finset.sum_singleton] at hpl
        exact hpl.trans (add_le_add le_rfl (hstep p_s a' hf s' q))
    have hih := ih (Nat.le_of_succ_le hi) hf
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith
end
end Erdos137.FinalPlan
#print axioms Erdos137.FinalPlan.var_step
