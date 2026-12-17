import UpFinalSheetPartWidths

set_option autoImplicit false

namespace Erdos137.FinalSheetAssembly

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlan
open Erdos137.FinalStage Erdos137.FinalClose Erdos137.FinalSheetHelpers
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative

open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- Single-leaf `Step 1` tag equivalence `PassNewTag (P.step1PassAt r idx hgrp) ≃ Fin n_kit`. -/
def step1PassTagEquiv
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
    (P : GridPassEnv B) (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (hgrp : 0 < fillerGrp A B.a_yg idx)
    {j_f : Fin (Fintype.card J_sym)} {y₀ : Parts X Z} {g₀ : Gal(E/ℚ)}
    {i_f : Fin ((B.a_yg y₀ g₀).n j_f)} {d_f : Fin (Module.finrank ℚ E)}
    (hsig : (eFiller A B.a_yg).symm idx = ⟨j_f.succ, y₀, g₀, (i_f, d_f)⟩) :
    Fin n_kit ≃ PassNewTag (P.step1PassAt r idx hgrp) :=
  let dg := galEquiv E d_f
  let cd := B.cycData y₀ g₀ j_f i_f
  have hsp := (B.cycData_spec y₀ g₀ j_f i_f).2.2 dg
  have hv := (B.a_yg y₀ g₀).valid j_f i_f
  have hw_pos : 0 < (B.a_yg y₀ g₀).w j_f i_f :=
    lt_of_le_of_lt (by positivity) (hv.2.2.1.trans_le hv.2.2.2.1)
  have hl : Real.log (cd.1 dg).resPrime.val ≤ (B.a_yg y₀ g₀).w j_f i_f := by
    rw [hsp.1]; exact hv.2.2.2.1
  have hp1 : 1 ≤ Real.log (cd.1 dg).resPrime.val := by
    rw [hsp.1]; exact B.ha_log y₀ g₀ j_f i_f
  let pass₀ := leafCyclePass (pairProj (Parts X Z) n_kit) (fun _ _ _ => rfl)
    (cd.2.1 dg) hsp.2.2.1 hsp.2.2.2.1 hsp.2.1 y₀
    (Real.log (portion y₀) + P.x_pos (filler G m₁ (fillerCount A B.a_yg) (r, idx)))
    B.ht_top hw_pos hl hp1 (B.hlog_cyc y₀ g₀ j_f i_f)
  have heq_pass : pass₀ = P.step1PassAt r idx hgrp := by
    unfold GridPassEnv.step1PassAt
    unfold fillerGrp at hgrp
    revert hgrp
    rw [hsig]
    intro _
    rfl
  ({ toFun := fun u_b => (⟨(y₀, u_b), PLift.up rfl, ⟨0, Nat.one_pos⟩⟩ : PassNewTag pass₀)
     invFun := fun b => b.1.2
     left_inv := fun _ => rfl
     right_inv := fun ⟨⟨y, u_b⟩, ⟨hy⟩, ⟨k, hk⟩⟩ => by
       subst hy
       change k < 1 at hk
       have hk0 : k = 0 := by omega
       subst hk0
       rfl } : Fin n_kit ≃ PassNewTag pass₀).trans (passNewTagCast heq_pass)

theorem step1PassTagEquiv_specs
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
    (P : GridPassEnv B)
    (i₀ : Fin (G * (m₁ + fillerCount A B.a_yg)))
    (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (hlt_grid : i₀ < filler G m₁ (fillerCount A B.a_yg) (r, idx))
    (hgrp : 0 < fillerGrp A B.a_yg idx)
    {j_f : Fin (Fintype.card J_sym)} {y₀ : Parts X Z} {g₀ : Gal(E/ℚ)}
    {i_f : Fin ((B.a_yg y₀ g₀).n j_f)} {d_f : Fin (Module.finrank ℚ E)}
    (hsig : (eFiller A B.a_yg).symm idx = ⟨j_f.succ, y₀, g₀, (i_f, d_f)⟩)
    (u_b : Fin n_kit) :
    let tag := step1PassTagEquiv P r idx hgrp hsig u_b
    let sl : Past.Index A.m i₀ X Z :=
      (⟨filler G m₁ (fillerCount A B.a_yg) (r, idx), hlt_grid⟩, .inr (), y₀)
    passNewKey (P.step1PassAt r idx hgrp) tag = (y₀, u_b) ∧
    passNewAct (P.step1PassAt r idx hgrp) tag = g₀ ∧
    passNewBand (P.step1PassAt r idx hgrp) tag =
      padded G (Past.old A.m i₀ (fun j => P.x_pos j.1) (gridSlotWidth B)
        (gridSlotWidth_pos B) sl) := by
  intro tag sl
  dsimp only [tag, step1PassTagEquiv, Equiv.trans_apply]
  rw [passNewTagCast_key, passNewTagCast_act, passNewTagCast_band]
  refine ⟨rfl, ?_, ?_⟩
  · change (leafPairStepAt _ _ _ y₀ (y₀, u_b)).g (PLift.up rfl) = g₀
    refine (leafPairStepAt_g _ _ _ y₀ (y₀,u_b) rfl).trans ?_
    exact ((B.cycData_spec y₀ g₀ j_f i_f).2.2 (galEquiv E d_f)).2.2.2.2
  ·
    have hw_eq : gridSlotWidth B (filler G m₁ (fillerCount A B.a_yg) (r, idx)) =
        (B.a_yg y₀ g₀).w j_f i_f := by
      rw [gridSlotWidth_filler]
      unfold fillerWidth
      rw [hsig]
      rfl
    exact congrArg (padded G) (pastOld_filler_eq_interval A.m i₀ (fun j => P.x_pos j.1) (gridSlotWidth B)
      (gridSlotWidth_pos B) ⟨filler G m₁ (fillerCount A B.a_yg) (r, idx), hlt_grid⟩ y₀
      hw_eq (by rw [← hw_eq]; exact gridSlotWidth_pos B _)).symm

/-- `Step 2` tag equivalence `PassNewTag (P.step2Pass r z_eff s) ≃ ...` via `B.zLoc`. -/
def step2PassTagEquiv
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
    (P : GridPassEnv B) [Nonempty (Parts X Z)]
    (r : Fin G) (z_eff : Fin m₁) (s : Fin (Fintype.card J_sym + 1)) :
    (Σ y : Parts X Z, Fin n_kit × (Σ g : Gal(E/ℚ), LocalSlots (symPatterns A y g) (B.a_yg y g) s)) ≃
      PassNewTag (P.step2Pass r z_eff s) where
  toFun := fun ⟨y, u_b, g, u_loc⟩ => ⟨(y, u_b), g, (B.zLoc y g s).symm u_loc⟩
  invFun := fun ⟨⟨y, u_b⟩, g, k⟩ => ⟨y, u_b, g, B.zLoc y g s k⟩
  left_inv := fun ⟨y, u_b, g, u_loc⟩ => by simp
  right_inv := fun ⟨⟨y, u_b⟩, g, k⟩ => by simp; erw [Equiv.symm_apply_apply]

theorem step2PassTagEquiv_specs
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
    (P : GridPassEnv B) [Nonempty (Parts X Z)]
    (r : Fin G) (z_eff : Fin m₁) (s : Fin (Fintype.card J_sym + 1))
    (y : Parts X Z) (u_b : Fin n_kit) (g : Gal(E/ℚ))
    (u_loc : LocalSlots (symPatterns A y g) (B.a_yg y g) s) :
    let tag := step2PassTagEquiv P r z_eff s ⟨y, u_b, g, u_loc⟩
    passNewKey (P.step2Pass r z_eff s) tag = (y, u_b) ∧
    passNewAct (P.step2Pass r z_eff s) tag = g ∧
    passNewBand (P.step2Pass r z_eff s) tag =
      padded G (placed (symPatterns A y g) (B.a_yg y g) B.hr_ord
        (mesh_start A.m (symActive A y g) B.hT) s (Real.log (portion y))
        (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z_eff)))
        (P.tWrapped r z_eff s y g) u_loc) := by
  refine ⟨rfl, rfl, ?_⟩
  change padded G (placed (symPatterns A y g) (B.a_yg y g) B.hr_ord
      (mesh_start A.m (symActive A y g) B.hT) s (Real.log (portion y))
      (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r, z_eff)))
      (P.tWrapped r z_eff s y g) (B.zLoc y g s ((B.zLoc y g s).symm u_loc))) = _
  rw [Equiv.apply_symm_apply]

end
end Erdos137.FinalSheetAssembly

#print axioms Erdos137.FinalSheetAssembly.step1PassTagEquiv_specs
#print axioms Erdos137.FinalSheetAssembly.step2PassTagEquiv_specs
