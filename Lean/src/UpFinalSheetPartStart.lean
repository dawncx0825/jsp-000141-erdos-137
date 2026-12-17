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
private theorem empty_stage_cast {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
    {st₁ st₂ : Cold.Shadow.Stage K A} (hst : st₁ = st₂) :
    ∃ iso : st₁.env.IsIso st₂.env (Equiv.cast (congrArg Cold.Shadow.Stage.Y hst)),
      st₂.aux.pull iso.local = st₁.aux ∧ st₁.base = st₂.base := by
  subst hst
  have hcast_eq : Equiv.cast (congrArg Cold.Shadow.Stage.Y (rfl : st₁ = st₁)) = Equiv.refl st₁.Y := by
    ext x; rfl
  rw [hcast_eq]
  refine ⟨isIso_refl st₁.env, ?_, rfl⟩
  exact (test_pull_congr (isIso_refl st₁.env).local st₁.env.local_id rfl st₁.aux).trans
    (test_pull_id st₁.env.local_id st₁.aux)

theorem var_start {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X_m Z₀ n_kit d_kit G r₄ : ℕ} [NeZero n_kit] [NeZero r₄] {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Cell X_m) Z₀ n_kit d_kit C_kit ε_kit)
    {e_c H_f : ℝ} {f_sec : Parts X_m Z₀ → Sector} {J : Sector}
    (F₀ : Factory E (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) PUnit.{1} n_kit e_c (fun _ => H_f)
      portion (fun l _ => f_sec l) 0 Finset.univ J)
    (hf_mass : ∀ l, (f_sec l).mass = J.mass)
    (t_top : ℝ) (a₀ b₀ : (Fin G → Fin r₄) → ℕ)
    (q : Fin G → Fin r₄) (ha₀ : 0 < a₀ q) (hb₀ : 0 < b₀ q)
    (W : WindowPrice.System E)
    {top s_open ε_aux δ_bound : ℝ} (hJ : 0 < J.mass) (htop : 0 ≤ top)
    (hs_nn : 0 ≤ s_open) (he0 : 0 ≤ e_c) (hε_aux : 0 < ε_aux)
    (hs_open : ∀ i : Pool.Places T_kit,
      2 * (top + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e_c * (s_open / 2)) *
        (poolKit_fullExtent r_kit (a₀ q) (b₀ q) i : ℝ) ≤ s_open)
    (hHf : s_open + top +
      (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e_c * (s_open / 2) + s_open / 2 ≤ H_f)
    (hδ : 4 * (∑ i : Pool.Places T_kit, cirFallSum r_kit (a₀ q) (b₀ q) i top (F₀.D PUnit.unit)) +
      3 * (J.mass * ((circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e_c * (s_open / 2)) *
        r_kit.ctx.logSize (poolKit_fullExtent r_kit (a₀ q) (b₀ q))) +
      6 * (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).work.err + ε_aux ≤
      δ_bound * ((n_kit : ℝ) * J.mass)) :
    let u := multiLeafInitTape r_kit f_sec t_top a₀ b₀ q
    let F_impl := multiLeafFactory r_kit F₀
    let hs₀ : ∀ (q_u : PUnit.{1}) (l : Parts X_m Z₀) (i : Fin n_kit),
        (fun p : Parts X_m Z₀ × Fin n_kit => f_sec p.1)
          (pairProj (Parts X_m Z₀) n_kit q_u l i) = f_sec l := fun _ _ _ => rfl
    J.mass * top * r_kit.ctx.logSize (poolKit_fullExtent r_kit (a₀ q) (b₀ q)) -
      δ_bound * ((n_kit : ℝ) * J.mass) ≤
      coordVar u F_impl hs₀ W (multiLeaf_uMod r_kit (a₀ q) (b₀ q)) top := by
  intro u F_impl hs₀
  let _ := multiLeafInput_finite r_kit (a₀ q) (b₀ q)
  let _ := multiLeafInput_nonempty r_kit (a₀ q) (b₀ q)
  let r := Context.ask E PUnit.{1} n_kit J (multiLeaf_uMod r_kit (a₀ q) (b₀ q)) top
  let F := multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)
  let D := detTapeFleet u F_impl hs₀
  have lower := initial_net F r
    (multiLeaf_goodOpening W r_kit F₀ hf_mass ha₀ hb₀ hs_nn htop he0 hε_aux hs_open hHf)
  refine (sub_le_sub_left hδ _).trans (lower.trans (le_of_eq ?_))
  obtain ⟨iso,haux,hbase⟩ := empty_stage_cast (detTapeFleet_multiLeafInit_work_eq r_kit F₀ t_top a₀ b₀ q)
  have hm : u.marks = 0 := by
    change ∑ i : Empty, _ = 0
    simp
  have hc : Alphabet.capacity (fun p : Parts X_m Z₀ × Fin n_kit => f_sec p.1)
      u.key u.bands u.top = 0 := by
    change ∑ i : Empty, _ = 0
    simp
  unfold coordVar
  rw [hm,hc]
  change (page F 0 0).net W r = (page D 0 0).net W r
  unfold Page.net
  refine congrArg₂ (· - ·) ?_ (congrArg (· + (0:ℝ)) hbase.symm)
  change W.C.cost ((0 : Test E _).pull F.work.loc + F.work.aux + outputs r (vector_typed F)) =
    W.C.cost ((0 : Test E _).pull D.work.loc + D.work.aux + outputs r (vector_typed D))
  rw [map_zero,zero_add,map_zero,zero_add,← W.C_transfer.cost_iso iso,map_add]
  refine congrArg _ (congrArg₂ (· + ·) haux ?_)
  simp only [outputs, map_sum, Test.tap, Test.pull_run, Cmd.pull, Tap.pull]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with ⟨⟨⟩,i⟩
  refine congrArg (fun z => Test.run (.tap z) top) (Tap.ext rfl ?_ rfl)
  funext y
  exact congrFun (detTapeFleet_multiLeafInit_out_eq r_kit F₀ t_top a₀ b₀ q y) i

end
end Erdos137.FinalPlan
#print axioms Erdos137.FinalPlan.var_start
