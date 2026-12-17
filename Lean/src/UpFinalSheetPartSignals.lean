import UpFinalSheetPartRms
import UpFinalSheetPartVol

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

/-- Live Piece 1 coordinate word `plainWords p_sel u₀ (w, e_rk.symm (.inl (.inl i_sym)))`. -/
def liveWord {J_sym : Type} [Fintype J_sym] {n_coord G : ℕ}
    (e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym))
    (p_sel : Fin G) (u₀ : Fin (r₄Card J_sym n_coord))
    (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
    (i_sym : J_sym) : Fin G → Fin (r₄Card J_sym n_coord) :=
  plainWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀
    (w, (((e_rk.symm (.inl (.inl i_sym))).castAdd (rkCard J_sym n_coord)).castAdd
      (r₂Card J_sym n_coord)))

/-- Construct `Signals J_sym E X Z G` directly over the product `Env.pi` of live Piece 1
`coordTape`s, with `Δ_W = (G : ℝ) ^ (-1 : ℤ)` slack absorbing both `ε_kit = G ^ (-2)` and `playErr`. -/
def mkSheetSignals
    {K E J_sym : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E] [Algebra K E]
    {X Z M n_coord G m₁ D_alloc d_kit : ℕ} [NeZero M] [NeZero (batch G)]
    {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
    (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Erdos137.Up.good K M)
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ C_kit : ℝ}
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {B : GridAllocBase A n_coord G m₁ (batch G) C_alloc C₀ D_alloc T_kit}
    (P : GridPassEnv B) [Nonempty (Parts X Z)]
    (r_kit : Pool.Kit T_kit v_kit (Bool × Cell X) Z (batch G) d_kit C_kit ((G : ℝ) ^ (-2 : ℤ)))
    (f_sec : Parts X Z → Sector) (J : Sector)
    (hf_mass : ∀ l, (f_sec l).mass = J.mass) (hJ_pos : 0 < J.mass)
    (a₀ b₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ)
    {R_p : ℝ} (hRp_nn : 0 ≤ R_p)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    (hG_pos : 0 < G)
    {p_sel : Fin G} {a_base : History G (Fin m₁)} (hf : Filled p_sel.val a_base)
    (i_sel : Fin m₁) (u₀ : Fin (r₄Card J_sym n_coord))
    (W_row : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀ → ℝ)
    (hW_amount : ∀ (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀) (i_sym : J_sym),
      let q := liveWord B.e_rk p_sel u₀ w i_sym
      Pool.amount v_kit T_kit (batch G) (Pool.denom (Bool × Cell X) Z * d_kit)
        (Pool.denom (Bool × Cell X) Z * a₀ q) (Pool.denom (Bool × Cell X) Z * b₀ q) ≤
        W_row w - (G : ℝ) ^ (-1 : ℤ))
    (hε_portion : ∀ y : Parts X Z,
      2 * (G : ℝ) ^ (-2 : ℤ) ≤ portion y * (G : ℝ) ^ (-1 : ℤ))
    (herr_small :
      let E_max := ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
        (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
        (Real.exp R_p * basisSumSup E)
      ∀ (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
        (i_sym : J_sym) (y : Parts X Z),
        let q := liveWord B.e_rk p_sel u₀ w i_sym
        let A_q := Pool.amount v_kit T_kit (batch G) (Pool.denom (Bool × Cell X) Z * d_kit)
          (Pool.denom (Bool × Cell X) Z * a₀ q) (Pool.denom (Bool × Cell X) Z * b₀ q)
        (1 + (G : ℝ) ^ 2) * ((G : ℝ) * E_max) ^ 2 ≤
          (G : ℝ) ^ (-2 : ℤ) *
            Real.exp (portion y * A_q + Width.sphereTerm E + (G : ℝ) ^ (-2 : ℤ)) ^ 2) :
    Signals J_sym E X Z G :=
  let Rows := OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀
  letI : Nonempty Rows := ⟨⟨fun _ => u₀, rfl⟩⟩
  let a_sel := Function.update a_base p_sel (some i_sel)
  let init₀ := multiLeafInitTape r_kit f_sec B.t_top a₀ b₀
  let T_live : Rows × J_sym → Tape E (Parts X Z × Fin (batch G)) (fun p => f_sec p.1) B.t_top :=
    fun q => coordTape init₀ P.jointPasses a_sel (liveWord B.e_rk p_sel u₀ q.1 q.2)
  let θ : ℝ := -P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (p_sel, i_sel))
  let C_cur : ∀ x : MarkIndex Rows J_sym X Z,
      Current E (Env.pi fun q : Rows × J_sym => (T_live q).A) (batch G) J.mass :=
    fun x =>
      { I := fun _ => f_sec x.2.2
        mass := fun _ => hf_mass x.2.2
        signal := fun u_b z => (T_live (x.1, x.2.1)).f (x.2.2, u_b) (z (x.1, x.2.1))
        typed := fun u_b =>
          ((T_live (x.1, x.2.1)).typed (x.2.2, u_b)).comp
            (Erdos137.FinalPlan.localPi (fun q : Rows × J_sym => (T_live q).A) (x.1, x.2.1)) }
  { S := ∀ q : Rows × J_sym, (T_live q).X
    env := Env.pi fun q : Rows × J_sym => (T_live q).A
    J := Rows
    κ := Real.exp (-θ)
    hk := Real.exp_pos _
    ω₀ := J.mass
    pos := hJ_pos
    ω := fun _ => J.mass
    dev := fun _ => by
      simp only [sub_self, abs_zero]
      exact mul_nonneg (Calendar.eps_pos G).le hJ_pos.le
    C := C_cur
    H := (G : ℝ) ^ 300
    Y := fun w i_sym y =>
      Real.exp (Up.offset hζ V fee D_leaf (W_row w) (sheetOldVol B p_sel w.1) i_sym y)
    nonneg := fun _ _ _ => (Real.exp_pos _).le
    W := W_row
    old := fun w y => sheetOldVol B p_sel w.1 y
    rms := fun x => by
      let q_w := liveWord B.e_rk p_sel u₀ x.1 x.2.1
      let A_q := Pool.amount v_kit T_kit (batch G) (Pool.denom (Bool × Cell X) Z * d_kit)
        (Pool.denom (Bool × Cell X) Z * a₀ q_w) (Pool.denom (Bool × Cell X) Z * b₀ q_w)
      let W_leaf := portion x.2.2 * A_q + Real.log |(B.coordProd a_sel q_w x.2.2 : ℝ)|
      have hsq : (C_cur x).square ≤
          Real.exp (W_leaf + Width.sphereTerm E + 2 * (G : ℝ) ^ (-2 : ℤ)) ^ 2 := by
        refine current_square_le_of_expect_ms (C_cur x) ?_
        have hpi := expect_pi_coord_finite
          (X := fun q' : Rows × J_sym => (T_live q').X) (x.1, x.2.1)
          (fun y_q => Width.ms (fun u_b => (T_live (x.1, x.2.1)).f (x.2.2, u_b) y_q))
        change (letI := Fintype.ofFinite (∀ q' : Rows × J_sym, (T_live q').X);
          𝔼 z : (∀ q' : Rows × J_sym, (T_live q').X),
            Width.ms (fun u_b => (T_live (x.1, x.2.1)).f (x.2.2, u_b) (z (x.1, x.2.1)))) ≤ _
        rw [hpi]
        exact coordTape_ms_expect_le P r_kit a₀ b₀ hRp_nn hR_s hR_a hG_pos a_sel q_w x.2.2
          (herr_small x.1 x.2.1 x.2.2)
      refine current_square_le_Y_sq hζ hm hg hu V fee D_leaf hsq (Real.exp_pos _)
        (Real.log_exp _) ?_ (hε_portion x.2.2)
      have hA_le : portion x.2.2 * A_q ≤ portion x.2.2 * (W_row x.1 - (G : ℝ) ^ (-1 : ℤ)) :=
        mul_le_mul_of_nonneg_left (hW_amount x.1 x.2.1) (portion_pos x.2.2).le
      have hP_le := log_abs_coordProd_le_sheetOldVol B hf i_sel u₀ x.1 x.2.1 x.2.2
      dsimp only [W_leaf]
      exact add_le_add hA_le hP_le }

/-- `Signals.widths` companion for `mkSheetSignals`. -/
theorem mkSheetSignals_widths
    {K E J_sym : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E] [IsTotallyComplex E] [Algebra K E]
    {X Z M n_coord G m₁ D_alloc d_kit : ℕ} [NeZero M] [NeZero (batch G)]
    {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
    (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Erdos137.Up.good K M)
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ C_kit : ℝ}
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {B : GridAllocBase A n_coord G m₁ (batch G) C_alloc C₀ D_alloc T_kit}
    (P : GridPassEnv B) [Nonempty (Parts X Z)]
    (r_kit : Pool.Kit T_kit v_kit (Bool × Cell X) Z (batch G) d_kit C_kit ((G : ℝ) ^ (-2 : ℤ)))
    (f_sec : Parts X Z → Sector) (J : Sector)
    (hf_mass : ∀ l, (f_sec l).mass = J.mass) (hJ_pos : 0 < J.mass)
    (a₀ b₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ)
    {R_p : ℝ} (hRp_nn : 0 ≤ R_p)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    (hG_pos : 0 < G)
    {p_sel : Fin G} {a_base : History G (Fin m₁)} (hf : Filled p_sel.val a_base)
    (i_sel : Fin m₁) (u₀ : Fin (r₄Card J_sym n_coord))
    (W_row : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀ → ℝ)
    (hW_amount : ∀ (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀) (i_sym : J_sym),
      let q := liveWord B.e_rk p_sel u₀ w i_sym
      Pool.amount v_kit T_kit (batch G) (Pool.denom (Bool × Cell X) Z * d_kit)
        (Pool.denom (Bool × Cell X) Z * a₀ q) (Pool.denom (Bool × Cell X) Z * b₀ q) ≤
        W_row w - (G : ℝ) ^ (-1 : ℤ))
    (hε_portion : ∀ y : Parts X Z,
      2 * (G : ℝ) ^ (-2 : ℤ) ≤ portion y * (G : ℝ) ^ (-1 : ℤ))
    (herr_small :
      let E_max := ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
        (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
        (Real.exp R_p * basisSumSup E)
      ∀ (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
        (i_sym : J_sym) (y : Parts X Z),
        let q := liveWord B.e_rk p_sel u₀ w i_sym
        let A_q := Pool.amount v_kit T_kit (batch G) (Pool.denom (Bool × Cell X) Z * d_kit)
          (Pool.denom (Bool × Cell X) Z * a₀ q) (Pool.denom (Bool × Cell X) Z * b₀ q)
        (1 + (G : ℝ) ^ 2) * ((G : ℝ) * E_max) ^ 2 ≤
          (G : ℝ) ^ (-2 : ℤ) *
            Real.exp (portion y * A_q + Width.sphereTerm E + (G : ℝ) ^ (-2 : ℤ)) ^ 2)
    (m_wid : ℕ)
    (hlo : ∀ (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
      (i_sym : J_sym) (y : Parts X Z),
      Real.log (G : ℝ) ≤ Up.offset hζ V fee D_leaf (W_row w) (sheetOldVol B p_sel w.1) i_sym y)
    (hhi : ∀ (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
      (i_sym : J_sym) (y : Parts X Z),
      Up.offset hζ V fee D_leaf (W_row w) (sheetOldVol B p_sel w.1) i_sym y ≤ (G : ℝ) ^ m_wid) :
    (mkSheetSignals hζ hm hg hu P r_kit f_sec J hf_mass hJ_pos a₀ b₀ hRp_nn hR_s hR_a
      hG_pos hf i_sel u₀ W_row hW_amount hε_portion herr_small).widths hζ V fee D_leaf m_wid :=
  signals_widths_of_exp_offset hζ
    (mkSheetSignals hζ hm hg hu P r_kit f_sec J hf_mass hJ_pos a₀ b₀ hRp_nn hR_s hR_a
      hG_pos hf i_sel u₀ W_row hW_amount hε_portion herr_small)
    m_wid (by exact_mod_cast hG_pos) (fun _ _ _ => rfl) hlo hhi

end
end Erdos137.FinalSheetAssembly

#print axioms Erdos137.FinalSheetAssembly.mkSheetSignals_widths
