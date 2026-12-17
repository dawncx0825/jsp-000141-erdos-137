import UpFinalJointVary
import UpFinalJointSplit
import UpFinalJointCost
import UpFinalJointStamp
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
attribute [local instance] joint_bose joint_segre
set_option maxHeartbeats 3200000 in
theorem joint_polar_selection {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
    [DecidableEq J_sym] [IsGalois ℚ E] {X Z M n_coord : ℕ} [NeZero M]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf}
    {e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym)}
    {z_pow : ℕ} {hz_eq : Z + 1 = 2 ^ z_pow}
    [NeZero (rkCard J_sym n_coord)]
    {T T_kit : Finset (FinPlace E)}
    {C₀ H_req D₀_req ε_clean : ℝ}
    {b_start l_step a_step G g τ : ℕ}
    {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
    (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p)
    (P : GridPassEnv S.B) (W : WindowPrice.System E) :
    Nonempty (JointSelection S P W) := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  letI : NeZero (r₂Card J_sym n_coord) := neZero_r₂Card
  letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
  letI : NeZero (batch G) := S.hn_kit
  letI : NeZero (G ^ 2) := S.hm₁
  letI : ∀ (a : History G (Fin (G ^ 2))) (q : Fin G → Fin (r₄Card J_sym n_coord)),
      Fintype (S.coordY P a q) := fun _ _ => Fintype.ofFinite _
  letI : ∀ (a : History G (Fin (G ^ 2))) (q : Fin G → Fin (r₄Card J_sym n_coord)),
      Nonempty (S.coordY P a q) := fun a q => (detTapeFleet (S.tape P a q) S.F_impl S.hs₀).work.ne
  let rk := rkCard J_sym n_coord
  let r₂ := r₂Card J_sym n_coord
  let r₄ := r₄Card J_sym n_coord
  let sw := S.mkSweepScale P (fun j : Fin (τ + 1) => j.val) (fun j => by omega)
  let s₀ : Fin (G ^ 2) := ⟨0, S.hm₁.pos⟩
  have h10_le_5 : (G : ℝ) ^ (-10 : ℤ) ≤ (G : ℝ) ^ (-5 : ℤ) :=
    zpow_le_zpow_right₀ (by have := S.hG4; exact_mod_cast (by omega : 1 ≤ G)) (by decide)
  have hslope_eq := markedFill_slope_eq_exact A S.B.e_rk S.D₀_res S.W_0 P.J₀ P.shiftFill
    (fun k => P.bandFill k) (GridPassEnv.tauFill (B := S.B)) P.bandFill_bound P.bandFill_sep
  have hsum_log : (∑ q : Fin G → Fin r₄, S.r_kit.ctx.logSize (poolKit_fullExtent S.r_kit (S.a₀ q) (S.b₀ q))) =
      ((Fintype.card (Fin G → Fin r₄) : ℝ) * (batch G : ℝ)) * (S.Cf P).slope 1 := by
    have hpt : ∀ q : Fin G → Fin r₄,
        S.r_kit.ctx.logSize (poolKit_fullExtent S.r_kit (S.a₀ q) (S.b₀ q)) =
          (batch G : ℝ) * ((Module.finrank ℚ E : ℝ) * (S.W_0 + ∑ r : Fin G, discount rk S.D₀_res (q r))) := by
      intro q; rw [multiLeaf_amount_eq_logSize, S.hamount_exact q]; ring
    have hslope : (S.Cf P).slope 1 =
        (∑ q : Fin G → Fin r₄, (Module.finrank ℚ E : ℝ) * (S.W_0 + ∑ r : Fin G, discount rk S.D₀_res (q r))) /
          (Fintype.card (Fin G → Fin r₄) : ℝ) := by
      rw [hslope_eq.2.2, Finset.expect_eq_sum_div_card, Finset.card_univ]
    rw [Finset.sum_congr rfl fun q _ => hpt q, ← Finset.mul_sum, hslope]
    have hne : (Fintype.card (Fin G → Fin r₄) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  have hstep_all := P.globalPackets_step_cost_le S.r_kit S.hC_kit_pos.le hz_eq (etaCirc G)
    (heightCirc G) (ellCirc G) S.hN (heightCirc_nonneg G) (ellCirc_nonneg G)
    (by rw [S.hB_top]; positivity) S.a₀ S.b₀ S.hRp_nn (by positivity) S.hR_s S.hR_a
    S.hamount_le_G41 S.hϵ_quote
  have hinit_all : ∀ l : Fin (τ + 1), -((G : ℝ) ^ (-5 : ℤ)) ≤
      Packets.error W (S.packets P (fun _ => none)) l ((S.Cf P).slope (S.k_sel l)) (S.top / 2) := by
    intro l
    letI : NeZero (S.k_sel l) := Carry.prefix_ne T b_start l_step l.val
    refine globalPackets_empty_lowerStart S.r_kit S.F₀ S.hf_sec_mass S.B.t_top S.a₀ S.b₀
      (fun q => coordA_pos _ _ _ _ _ q) (fun _ => Nat.succ_pos _) P.jointPasses W (S.Cf P)
      S.k_sel S.top 0 ((G : ℝ) ^ (-5 : ℤ)) S.s_open S.ε_aux S.hJ_pos (fun _ => by positivity)
      S.htop_pos.le (etaCirc_pos G).le (fun _ => by have := S.hJ_pos; have := NeZero.pos (batch G); have := S.hG4; positivity)
      S.hs_open_cond (fun _ => S.hs_open_Hf) l (S.hprefix_dvd l.val (by omega)) ?_
    dsimp only
    rw [hsum_log]
    have hδ_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin G → Fin r₄))) fun q _ => S.hδ_open_le q
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hδ_sum
    have hsc : Joint.scale G r₄ (batch G) S.J.mass =
        S.J.mass * ((Fintype.card (Fin G → Fin r₄) : ℝ) * (batch G : ℝ)) := by
      unfold Joint.scale; ring
    have hsc_nn : 0 ≤ Joint.scale G r₄ (batch G) S.J.mass := by
      have := S.hJ_pos; unfold Joint.scale; positivity
    have hprod := mul_nonneg (sub_nonneg.mpr h10_le_5) hsc_nn
    have h2 : S.top / 2 * (S.Cf P).slope 1 * Joint.scale G r₄ (batch G) S.J.mass =
        S.top / 2 * (S.Cf P).slope 1 * (S.J.mass * ((Fintype.card (Fin G → Fin r₄) : ℝ) * (batch G : ℝ))) := by
      rw [hsc]
    have h3 : ((Fintype.card (Fin G → Fin r₄) : ℕ) : ℝ) * ((G : ℝ) ^ (-10 : ℤ) * ((batch G : ℝ) * S.J.mass)) =
        (G : ℝ) ^ (-10 : ℤ) * Joint.scale G r₄ (batch G) S.J.mass := by
      rw [hsc]; ring
    dsimp only [r₄, JointSetup.J] at hδ_sum hprod h2 h3 ⊢
    linarith only [hprod, h2, h3, hδ_sum]
  have hends_all : ∀ i ≤ G, ∀ a' : History G (Fin (G ^ 2)), Filled i a' → ∀ l : Fin (τ + 1),
      Packets.error W (S.packets P a') l ((S.Cf P).slope (S.k_sel l)) 0 ≤ (G : ℝ) ^ (-5 : ℤ) ∧
      Packets.error W (S.packets P a') l ((S.Cf P).slope (S.k_sel l)) S.top ≤ (G : ℝ) ^ (-5 : ℤ) := by
    intro _ _ a' _ l
    refine (P.globalPackets_endpoints_of_multiLeaf (S.Cf P) S.r_kit S.hC_kit_pos.le hz_eq (etaCirc G)
      (heightCirc G) (ellCirc G) S.hN (heightCirc_nonneg G) (ellCirc_nonneg G)
      S.a₀ S.b₀ S.k_sel S.top 0 ((G : ℝ) ^ (-5 : ℤ)) ((G : ℝ) ^ (-10 : ℤ)) W a'
      S.htop_pos.le (by rw [S.hB_top]; exact pow_le_pow_right₀ (by have := S.hG4; exact_mod_cast (by omega : 1 ≤ G)) (by decide))
      S.htop_Hf (fun l' => (S.hρ_orbit (b_start + l'.val * l_step)).2.2)
      S.hRp_nn (by positivity) S.hR_s S.hR_a S.hamount_le_G41 S.hρ_allow
      (by linarith [h10_le_5]) ?_) l
    dsimp only
    rw [← Finset.mul_sum, hsum_log]
    have hsc : Joint.scale G r₄ (batch G) S.J.mass =
        S.J.mass * ((Fintype.card (Fin G → Fin r₄) : ℝ) * (batch G : ℝ)) := by unfold Joint.scale; ring
    have hsc_nn : 0 ≤ Joint.scale G r₄ (batch G) S.J.mass := by
      have := S.hJ_pos; unfold Joint.scale; positivity
    have h2 : S.top * (S.Cf P).slope 1 * Joint.scale G r₄ (batch G) S.J.mass =
        S.top * (S.Cf P).slope 1 * (S.J.mass * ((Fintype.card (Fin G → Fin r₄) : ℝ) * (batch G : ℝ))) := by
      rw [hsc]
    have hprod := mul_nonneg (sub_nonneg.mpr h10_le_5) hsc_nn
    dsimp only [r₄, JointSetup.J] at h2 hprod ⊢
    nlinarith only [hprod, h2]
  have hξ_pos : 0 < S.ξ_sel := by dsimp [JointSetup.ξ_sel]; have := S.hε_clean_pos; positivity
  have hη_pos : 0 < S.η_sel := by dsimp [JointSetup.η_sel]; positivity
  have hδ_pos : 0 < S.δ_round := by
    dsimp [JointSetup.δ_round]; have := S.hH_sel_pos
    have : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := E))
    positivity
  -- First select a basal state, then construct the dependent packet decomposition.
  obtain ⟨p_sel, x_st, hx, hExt⟩ := globalPackets_select_shift_lower (g := g) (ε := (G : ℝ)^(-5:ℤ)) (ζ := (G : ℝ)^(-5:ℤ)) (ρ := (G : ℝ)^(-10:ℤ)) (H_low := S.top) (D := S.D₁) (H := S.H_sel) (η := S.η_sel)
    (S.Cf P) S.init₀ P.jointPasses
    (fun _ => S.F_impl) S.hs₀ (fun _ => Cut.full S.J) (fun _ => le_rfl) S.k_sel S.top S.J.mass 0 W
    S.hΔ₀_nn sw (fun _ _ a' _ => S.mkRawPacketShift P (fun j : Fin (τ + 1) => j.val) (fun j => by omega) a')
    (by rw [S.hB_top]; positivity) S.hJ_pos (by positivity) (by positivity) S.htop_pos.le S.htop_Hf
    (by simp [levelTop])
    (fun l _ k' hpow => (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (portion_depth_le_partsDepthBound l hpow)) S.htop_pos.le).trans S.htop_em)
    (fun p' s' i' l' => Or.inr (S.jointPasses_legal_prefix P p' s' i' (i_idx := l'.val) (by omega)))
    hstep_all hinit_all hends_all S.hH_sel_pos S.hg_ge1 S.hG_eq S.hcap_GH S.hcap_g6
    (by
      have hG5 : (0 : ℝ) ≤ (G : ℝ) ^ 5 / 2 := by positivity
      dsimp only [JointSetup.D₁, JointSetup.H_sel]; linarith only [S.hD_lvl_half, hG5])
    (by
      have hG5 : (0 : ℝ) ≤ (G : ℝ) ^ 5 / 2 := by positivity
      dsimp only [JointSetup.D₁, JointSetup.H_sel, JointSetup.top]; linarith only [S.ht_top_mid, hG5])
    S.hgap_main
  let a_base := (x_st.basal p_sel s₀).history
  let Rows := OtherWords (m := fun _ : Fin G => r₄) p_sel S.u₀
  let mainW : Rows × Fin rk → Fin G → Fin r₄ := fun d => twinIndex p_sel S.u₀ (d.1, .inl (d.2.castAdd rk))
  let resW : Rows × Fin rk → Fin G → Fin r₄ := fun d => twinIndex p_sel S.u₀ (d.1, .inl (Fin.natAdd rk d.2))
  let blankW : Rows × Fin r₂ → Fin G → Fin r₄ := fun d => twinIndex p_sel S.u₀ (d.1, .inr d.2)
  let Y_main : Type := ∀ d : Rows × Fin rk, S.coordY P a_base (mainW d)
  let Y_res : Type := ∀ d : Rows × Fin rk, S.coordY P a_base (resW d)
  let Y_blank : Type := ∀ d : Rows × Fin r₂, S.coordY P a_base (blankW d)
  letI : Fintype Y_main := Fintype.ofFinite _
  letI : Nonempty Y_main := ⟨fun d => Classical.arbitrary _⟩
  letI : Fintype Y_res := Fintype.ofFinite _
  letI : Nonempty Y_res := ⟨fun d => Classical.arbitrary _⟩
  letI : Fintype Y_blank := Fintype.ofFinite _
  letI : Nonempty Y_blank := ⟨fun d => Classical.arbitrary _⟩
  let A_main : Env Y_main := Env.pi fun d => S.coordEnv P a_base (mainW d)
  let A_res : Env Y_res := Env.pi fun d => S.coordEnv P a_base (resW d)
  let A_blank : Env Y_blank := Env.pi fun d => S.coordEnv P a_base (blankW d)
  have hmain_same : ∀ i d, TapeSameData (S.tape P a_base (mainW d)) (S.tape P (x_st.basal p_sel i).history (mainW d)) :=
    fun i d => P.coordTape_basal_sameData S.init₀ hx.used s₀ i (mainW d)
  have hres_tape_eq : ∀ i d, S.tape P (x_st.basal p_sel i).history (resW d) = S.tape P a_base (resW d) := fun i d => by
    refine P.coordTape_basal_eq_of_symOf_zero S.init₀ hx.used i s₀ ?_
    change symOf S.B.e_rk (plainWords (m := fun _ : Fin G => r₄) p_sel S.u₀ (d.1, (Fin.natAdd rk d.2).castAdd r₂) p_sel) = 0
    rw [plain_at]; exact symOf_piece3 S.B.e_rk d.2
  have hblank_tape_eq : ∀ i d, S.tape P (x_st.basal p_sel i).history (blankW d) = S.tape P a_base (blankW d) := fun i d => by
    refine P.coordTape_basal_eq_of_symOf_zero S.init₀ hx.used i s₀ ?_
    change symOf S.B.e_rk (plainWords (m := fun _ : Fin G => r₄) p_sel S.u₀ (d.1, Fin.natAdd r₂ d.2) p_sel) = 0
    rw [plain_at]; exact symOf_piece4 S.B.e_rk d.2
  let raw : ∀ i : Fin (G ^ 2), RawPacketShift (S.Cf P) S.k_sel (S.packets P) sw (x_st.basal p_sel i).history S.Δ₀_shift :=
    fun i => S.mkRawPacketShift P (fun j : Fin (τ + 1) => j.val) (fun j => by omega) (x_st.basal p_sel i).history
  let e_left_idx : (Rows × Fin rk) ⊕ (Rows × Fin rk) ≃ Rows × Fin r₂ :=
    (Equiv.prodSumDistrib Rows (Fin rk) (Fin rk)).symm.trans ((Equiv.refl Rows).prodCongr finSumFinEquiv)
  let S_main : Fin (G ^ 2) → Fin (τ + 1) → Test E A_main := fun i l =>
    testPi (A := fun d => S.coordEnv P a_base (mainW d)) fun d =>
      (coordFullTest (S.tape P (x_st.basal p_sel i).history (mainW d)) S.F_impl S.hs₀ S.top (S.k_sel l)).pull
        ((hmain_same i d).spec S.F_impl S.hs₀).1.local
  let res_base : Test E A_res :=
    testPi (A := fun d => S.coordEnv P a_base (resW d)) fun d =>
      coordMarkerTest (S.tape P a_base (resW d)) S.F_impl S.hs₀
  let res_mod : ℕ → Test E A_res := fun m_val =>
    testPi (A := fun d => S.coordEnv P a_base (resW d)) fun d =>
      coordModTest (S.tape P a_base (resW d)) S.F_impl S.hs₀ S.top m_val
  let T_blank : ℕ → Test E A_blank := fun m_val =>
    testPi (A := fun d => S.coordEnv P a_base (blankW d)) fun d =>
      coordFullTest (S.tape P a_base (blankW d)) S.F_impl S.hs₀ S.top m_val
  let eM := fun i (d : Rows × Fin rk) => (hmain_same i d).equivY S.F_impl S.hs₀
  let eRes := fun i (d : Rows × Fin rk) => tapeYCast (hres_tape_eq i d).symm S.F_impl S.hs₀
  let eBlk := fun i (d : Rows × Fin r₂) => tapeYCast (hblank_tape_eq i d).symm S.F_impl S.hs₀
  let isoM := fun i (d : Rows × Fin rk) => ((hmain_same i d).spec S.F_impl S.hs₀).1
  let isoRes := fun i (d : Rows × Fin rk) => env_isIso_of_tape_eq (hres_tape_eq i d).symm S.F_impl S.hs₀
  let isoBlk := fun i (d : Rows × Fin r₂) => env_isIso_of_tape_eq (hblank_tape_eq i d).symm S.F_impl S.hs₀
  let ePair : Rows × (Fin rk ⊕ Fin rk) ≃ Rows × Fin r₂ := (Equiv.refl Rows).prodCongr finSumFinEquiv
  let Wd := fun i (d : Fin G → Fin r₄) => S.coordEnv P (x_st.basal p_sel i).history d
  let Wl := fun i (d : Rows × Fin r₂) => Wd i (twinIndex p_sel S.u₀ (d.1, .inl d.2))
  let eL : ∀ i, Y_main × Y_res ≃ ∀ d : Rows × Fin r₂, (raw i).X (twinIndex p_sel S.u₀ (d.1, .inl d.2)) := fun i =>
    splitBox (D := fun d => S.coordY P (x_st.basal p_sel i).history (twinIndex p_sel S.u₀ (d.1, .inl d.2)))
      ePair (Equiv.piCongrRight (eM i)) (Equiv.piCongrRight (eRes i))
  let eR : ∀ i, Y_blank ≃ ∀ d : Rows × Fin r₂, (raw i).X (twinIndex p_sel S.u₀ (d.1, .inr d.2)) := fun i =>
    Equiv.piCongrRight (eBlk i)
  have hiso_L : ∀ i, (A_main.prod A_res).IsIso (Env.pi (Wl i)) (eL i) := fun i =>
    (env_isIso_pi_split (E := Wl i) (g₁ := splitIndex ePair)
      (Equiv.piCongrRight (eM i)) (Equiv.piCongrRight (eRes i))
      (isIso_piCongrRight (eM i) (isoM i)) (isIso_piCongrRight (eRes i) (isoRes i))).symm
  have hiso_R : ∀ i, A_blank.IsIso
      (Env.pi fun d : Rows × Fin r₂ => Wd i (blankW d)) (eR i) := fun i =>
    isIso_piCongrRight (eBlk i) (isoBlk i)
  have hiso_full : ∀ i, (S.packets P (x_st.basal p_sel i).history).A.IsIso ((A_main.prod A_res).prod A_blank)
      ((raw i).e.trans (splitBox (twinIndex p_sel S.u₀) (eL i) (eR i)).symm) := fun i =>
    env_isIso_pi_split (E := Wd i) (g₁ := splitIndex (twinIndex p_sel S.u₀)) (eL i) (eR i) (hiso_L i) (hiso_R i)
  have hS_eq : ∀ (i : Fin (G ^ 2)) (l : Fin (τ + 1)), pairedTest (S_main i l) (res_base + res_mod (S.k_sel l)) =
      (testPi (A := fun d : Rows × Fin r₂ => S.coordEnv P (x_st.basal p_sel i).history (twinIndex p_sel S.u₀ (d.1, .inl d.2)))
        fun d => coordFullTest (S.tape P (x_st.basal p_sel i).history (twinIndex p_sel S.u₀ (d.1, .inl d.2)))
          S.F_impl S.hs₀ S.top (S.k_sel l)).pull (hiso_L i).local := fun i l => by
    have hm := congr_testPi (eM i) (isoM i)
      (fun d => coordFullTest (S.tape P (x_st.basal p_sel i).history (mainW d)) S.F_impl S.hs₀ S.top (S.k_sel l))
    have hr := congr_testPi (eRes i) (isoRes i)
      (fun d => coordFullTest (S.tape P (x_st.basal p_sel i).history (resW d)) S.F_impl S.hs₀ S.top (S.k_sel l))
    refine Eq.trans (congrArg₂ pairedTest hm (Eq.trans ?_ hr)) ?_
    · unfold res_base res_mod
      rw [testPi_add]
      refine congrArg (testPi (A := fun d => S.coordEnv P a_base (resW d))) (funext fun d => ?_)
      exact (coordFullTest_cast_pull (hres_tape_eq i d).symm S.F_impl S.hs₀ S.top (S.k_sel l)
        (isoRes i d).local).symm
    · exact split_testPi ePair (Wl i) (Equiv.piCongrRight (eM i)) (Equiv.piCongrRight (eRes i))
        (isIso_piCongrRight (eM i) (isoM i)) (isIso_piCongrRight (eRes i) (isoRes i))
        (hiso_L i).local (fun d => coordFullTest (S.tape P (x_st.basal p_sel i).history
          (twinIndex p_sel S.u₀ (d.1, .inl d.2))) S.F_impl S.hs₀ S.top (S.k_sel l))
  have hT_eq : ∀ (i : Fin (G ^ 2)) (l : Fin (τ + 1)), T_blank (S.k_sel l) =
      (testPi (A := fun d : Rows × Fin r₂ => S.coordEnv P (x_st.basal p_sel i).history (twinIndex p_sel S.u₀ (d.1, .inr d.2)))
        fun d => coordFullTest (S.tape P (x_st.basal p_sel i).history (twinIndex p_sel S.u₀ (d.1, .inr d.2)))
          S.F_impl S.hs₀ S.top (S.k_sel l)).pull (hiso_R i).local := fun i l => by
    have hb := congr_testPi (eBlk i) (isoBlk i)
      (fun d => coordFullTest (S.tape P (x_st.basal p_sel i).history (blankW d)) S.F_impl S.hs₀ S.top (S.k_sel l))
    refine Eq.trans ?_ hb
    refine congrArg (testPi (A := fun d => S.coordEnv P a_base (blankW d))) (funext fun d => ?_)
    exact (coordFullTest_cast_pull (hblank_tape_eq i d).symm S.F_impl S.hs₀ S.top (S.k_sel l)
      (isoBlk i d).local).symm
  let V₁ : ∀ i : Fin (G ^ 2), Trial.BlocksShift (n := r₂) (P := S.packets P) (m := sw) p_sel S.u₀ (A_main.prod A_res) A_blank (raw i) := fun i =>
    { left := eL i
      right := eR i
      iso := hiso_full i
      S := fun l => pairedTest (S_main i l) (res_base + res_mod (S.k_sel l))
      T := fun l => T_blank (S.k_sel l)
      tests := fun l => by
        rw [globalPackets_T_eq_testPi]
        rw [hS_eq i l, hT_eq i l]
        exact unsplit_testPi (twinIndex p_sel S.u₀) (Wd i) (eL i) (eR i)
          (hiso_L i) (hiso_R i) (hiso_full i).local
          (fun q => coordFullTest (S.tape P (x_st.basal p_sel i).history q) S.F_impl S.hs₀ S.top (S.k_sel l)) }
  have hact_main : ∀ i u g_r j ym yr,
      ((V₁ i).split S.hΔ₀_nn).f u (Pi.single (g_r, j.castAdd rk) 1) (ym, yr) =
        S.coordOut P (x_st.basal p_sel i).history (mainW (g_r, j))
          ((hmain_same i (g_r, j)).equivY S.F_impl S.hs₀ (ym (g_r, j))) u := fun i u g_r j ym yr => by
    change Trial.lin _ (Pi.single _ 1) (ym, yr) = _
    rw [Trial.single]; dsimp [Trial.Blocks.active, Trial.BlocksShift.toBlocks, V₁, eL]
    exact congrArg (fun y => S.coordOut P _ _ y u) (splitBox_left _ _ _ (ym, yr) (g_r, j))
  have hact_res : ∀ i u g_r j ym yr,
      ((V₁ i).split S.hΔ₀_nn).f u (Pi.single (g_r, Fin.natAdd rk j) 1) (ym, yr) =
        S.coordOut P a_base (resW (g_r, j)) (yr (g_r, j)) u := fun i u g_r j ym yr => by
    change Trial.lin _ (Pi.single _ 1) (ym, yr) = _
    rw [Trial.single]; dsimp [Trial.Blocks.active, Trial.BlocksShift.toBlocks, V₁, eL]
    erw [splitBox_right ((Equiv.refl Rows).prodCongr finSumFinEquiv) _ _ (ym, yr) (g_r, j)]
    exact coordOut_cast (hres_tape_eq i (g_r, j)).symm S.F_impl S.hs₀ (yr (g_r, j)) u
  have hblk_val : ∀ i u d yb,
      (V₁ i).blank u d yb = S.coordOut P a_base (blankW d) (yb d) u := fun i u d yb =>
    coordOut_cast (hblank_tape_eq i d).symm S.F_impl S.hs₀ (yb d) u
  have hact_blank : ∀ i u g_r j yb,
      ((V₁ i).split S.hΔ₀_nn).g u (Pi.single (g_r, j) 1) yb =
        S.coordOut P a_base (blankW (g_r, j)) (yb (g_r, j)) u := fun i u g_r j yb => by
    change Trial.lin _ (Pi.single _ 1) yb = _
    rw [Trial.single]; exact hblk_val i u (g_r, j) yb
  -- Endpoint bounds via `subslice_secant_bound`
  let F_sp := fun i => (V₁ i).split S.hΔ₀_nn
  let sc_row : ℝ := (batch G : ℝ) * S.J.mass * (Fintype.card Rows : ℝ)
  have hfill_basal : ∀ i : Fin (G ^ 2), Filled (p_sel.val + 1) (x_st.basal p_sel i).history :=
    fun i q => by
      change Function.update x_st.history p_sel (some i) q = none ↔ p_sel.val + 1 ≤ q.val
      by_cases hq : q = p_sel
      · subst q; simp
      · rw [Function.update_of_ne hq, hx.used q]
        have : q.val ≠ p_sel.val := fun h => hq (Fin.ext h); omega
  let θ_L : Fin r₂ → Fin r₄ := Fin.castAdd r₂
  let θ_R : Fin r₂ → Fin r₄ := Fin.natAdd r₂
  let θ_res : Fin rk → Fin r₄ := fun j => (Fin.natAdd rk j).castAdd r₂
  have htyped_sub : ∀ a (n : ℕ) (θ : Fin n → Fin r₄) (u : Fin (batch G)) (w : Word (subWidth r₄ p_sel n)),
      (Env.pi fun w => S.coordEnv P a (subLift p_sel θ w)).Typed (Cut.full S.J).J
        (datum (m := subWidth r₄ p_sel n)
          (subForm (fun w => S.coordY P a (subLift p_sel θ w))
            (fun w y => S.coordOut P a (subLift p_sel θ w) y u)) w) := by
    intro a n θ u w
    rw [datum_subForm]
    intro y₁ y₂ hy
    exact (((detTapeFleet (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀).typed PUnit.unit).post
      (fun v => v u)) (hy w)
  have hleft_cost : ∀ (i : Fin (G ^ 2)) (z : ℝ) (l : Fin (τ + 1)),
      W.C.cost ((V₁ i).S l + rowTest (F_sp i |>.program x_st S.D₁ 0 0 0).c
        (fun a_ig j => (F_sp i |>.program x_st S.D₁ 0 0 0).Φ a_ig (basis j))
        (fun a_ig j => ((F_sp i |>.program x_st S.D₁ 0 0 0).active a_ig (basis j)).mono ((F_sp i).c a_ig.1).le)
        (fun a_ig _ => (F_sp i |>.program x_st S.D₁ 0 0 0).d a_ig + z)) =
      W.C.cost (pack (b := batch G) (m := subWidth r₄ p_sel r₂) (subFactors p_sel x_st) (fun _ => Cut.full S.J)
        (fun u => subForm (fun w : Word (subWidth r₄ p_sel r₂) => S.coordY P (x_st.basal p_sel i).history (subLift p_sel θ_L w))
          (fun w y => S.coordOut P (x_st.basal p_sel i).history (subLift p_sel θ_L w) y u))
        (htyped_sub (x_st.basal p_sel i).history r₂ θ_L)
        (testPi (A := fun w => S.coordEnv P (x_st.basal p_sel i).history (subLift p_sel θ_L w))
          fun w => coordFullTest (S.tape P (x_st.basal p_sel i).history (subLift p_sel θ_L w)) S.F_impl S.hs₀ S.top (S.k_sel l))
        (Varying.depth (S.D₁ + z) (subStep (n_sub := r₂) p_sel x_st.step))) := by
    intro i z l
    refine pack_sub_cost p_sel S.u₀ θ_L x_st
      (S.coordY P (x_st.basal p_sel i).history) (S.coordEnv P (x_st.basal p_sel i).history)
      (fun q => coordFullTest (S.tape P (x_st.basal p_sel i).history q) S.F_impl S.hs₀ S.top (S.k_sel l))
      (fun _ : Fin (batch G) => Cut.full S.J) (fun u q y => S.coordOut P (x_st.basal p_sel i).history q y u)
      (htyped_sub (x_st.basal p_sel i).history r₂ θ_L)
      (fun d : Rows × Fin r₂ => twinIndex p_sel S.u₀ (d.1, .inl d.2))
      (funext fun d => subLift_subLanes p_sel S.u₀ θ_L d.1 d.2)
      (eL i) (hiso_L i) ((V₁ i).S l) (hS_eq i l)
      (fun a_ig j => (F_sp i |>.program x_st S.D₁ 0 0 0).Φ a_ig (basis j))
      (fun a_ig j => ((F_sp i |>.program x_st S.D₁ 0 0 0).active a_ig (basis j)).mono ((F_sp i).c a_ig.1).le)
      ?_ W S.D₁ z
    exact fun u g' j y => lin_half p_sel S.u₀ x_st (((V₁ i).toBlocks S.hΔ₀_nn).active u) g' j y
  have hright_cost : ∀ (z : ℝ) (l : Fin (τ + 1)),
      W.C.cost ((F_sp s₀ |>.program x_st S.D₁ 0 0 0).yTest ((F_sp s₀).T l) z) =
      W.C.cost (pack (b := batch G) (m := subWidth r₄ p_sel r₂) (subFactors p_sel x_st) (fun _ => Cut.full S.J)
        (fun u => subForm (fun w : Word (subWidth r₄ p_sel r₂) => S.coordY P a_base (subLift p_sel θ_R w))
          (fun w y => S.coordOut P a_base (subLift p_sel θ_R w) y u))
        (htyped_sub a_base r₂ θ_R)
        (testPi (A := fun w => S.coordEnv P a_base (subLift p_sel θ_R w))
          fun w => coordFullTest (S.tape P a_base (subLift p_sel θ_R w)) S.F_impl S.hs₀ S.top (S.k_sel l))
        (Varying.depth (S.D₁ + z) (subStep (n_sub := r₂) p_sel x_st.step))) := by
    intro z l
    refine pack_sub_cost p_sel S.u₀ θ_R x_st
      (S.coordY P a_base) (S.coordEnv P a_base)
      (fun q => coordFullTest (S.tape P a_base q) S.F_impl S.hs₀ S.top (S.k_sel l))
      (fun _ : Fin (batch G) => Cut.full S.J) (fun u q y => S.coordOut P a_base q y u)
      (htyped_sub a_base r₂ θ_R)
      (fun d : Rows × Fin r₂ => twinIndex p_sel S.u₀ (d.1, .inr d.2))
      (funext fun d => subLift_subLanes p_sel S.u₀ θ_R d.1 d.2)
      (eR s₀) (hiso_R s₀) ((V₁ s₀).T l) (hT_eq s₀ l)
      (fun a_ig j => (F_sp s₀ |>.program x_st S.D₁ 0 0 0).Ψ a_ig (basis j))
      (fun a_ig j => ((F_sp s₀ |>.program x_st S.D₁ 0 0 0).spare a_ig (basis j)).mono ((F_sp s₀).c a_ig.1).le)
      ?_ W S.D₁ z
    exact fun u g' j y => lin_half p_sel S.u₀ x_st (((V₁ s₀).toBlocks S.hΔ₀_nn).blank u) g' j y
  have hB_left : ∀ i (l : Fin (τ + 1)),
      |(F_sp i).leftMid W x_st S.D₁ S.H_sel l - (F_sp i).leftPay W x_st S.D₁ l -
        (S.H_sel / 2) * ((r₂ : ℝ) * (S.Cf P).offset p_sel (S.k_sel l) -
          (rk : ℝ) * (Module.finrank ℚ E : ℝ) * S.D₀_res)| ≤ S.ξ_sel / 2 := fun i l => by
    have hsb := S.subslice_secant_bound P W p_sel x_st hx p_sel.isLt (hfill_basal i) θ_L (by omega : l.val < τ + 1 + a_step)
      (z := S.H_sel / 2) ⟨by linarith [S.hH_sel_pos], by linarith [S.hH_sel_pos]⟩
    dsimp only at hsb
    have hdisc : (∑ j : Fin r₂, discount rk S.D₀_res (θ_L j)) = -((rk : ℝ) * S.D₀_res) :=
      sum_discount_left rk S.D₀_res
    rw [hdisc] at hsb
    have hlm : (F_sp i).leftMid W x_st S.D₁ S.H_sel l =
        W.C.cost ((V₁ i).S l + rowTest (F_sp i |>.program x_st S.D₁ 0 0 0).c
          (fun a_ig j => (F_sp i |>.program x_st S.D₁ 0 0 0).Φ a_ig (basis j))
          (fun a_ig j => ((F_sp i |>.program x_st S.D₁ 0 0 0).active a_ig (basis j)).mono ((F_sp i).c a_ig.1).le)
          (fun a_ig _ => (F_sp i |>.program x_st S.D₁ 0 0 0).d a_ig + S.H_sel / 2)) / sc_row := by
      unfold Split.leftMid RowProgram.center mid
      simp only [Split.program, evenDepth, Nat.zero_min, Nat.cast_zero, zero_mul, sub_zero]
      rfl
    have hlp : (F_sp i).leftPay W x_st S.D₁ l =
        W.C.cost ((V₁ i).S l + rowTest (F_sp i |>.program x_st S.D₁ 0 0 0).c
          (fun a_ig j => (F_sp i |>.program x_st S.D₁ 0 0 0).Φ a_ig (basis j))
          (fun a_ig j => ((F_sp i |>.program x_st S.D₁ 0 0 0).active a_ig (basis j)).mono ((F_sp i).c a_ig.1).le)
          (fun a_ig _ => (F_sp i |>.program x_st S.D₁ 0 0 0).d a_ig + 0)) / sc_row := by
      simp only [Split.leftPay, RowProgram.leftBase, add_zero]
      rfl
    rw [hlm, hlp, hleft_cost i (S.H_sel / 2) l, hleft_cost i 0 l]
    rw [show (r₂ : ℝ) * (S.Cf P).offset p_sel (S.k_sel l) -
          (rk : ℝ) * (Module.finrank ℚ E : ℝ) * S.D₀_res =
        (r₂ : ℝ) * (S.Cf P).offset p_sel (S.k_sel l) +
          (Module.finrank ℚ E : ℝ) * -((rk : ℝ) * S.D₀_res) by ring]
    exact hsb
  have hB_right : ∀ z ∈ Set.Icc 0 S.H_sel, ∀ l : Fin (τ + 1),
      |(F_sp s₀).rightPay W x_st S.D₁ z l - (F_sp s₀).rightPay W x_st S.D₁ 0 l -
        z * ((r₂ : ℝ) * (S.Cf P).offset p_sel (S.k_sel l))| ≤ S.ξ_sel / 2 := fun z hz l => by
    have hsb := S.subslice_secant_bound P W p_sel x_st hx p_sel.isLt (hfill_basal s₀) θ_R (by omega : l.val < τ + 1 + a_step) hz
    dsimp only at hsb
    have hdisc : (∑ j : Fin r₂, discount rk S.D₀_res (θ_R j)) = 0 :=
      Finset.sum_eq_zero fun j _ => discount_piece4 rk S.D₀_res j
    rw [hdisc, mul_zero] at hsb
    simp only [add_zero] at hsb
    unfold Split.rightPay
    rw [hright_cost z l, hright_cost 0 l, add_zero]
    exact hsb
  have hsmall : (r₄ : ℝ) * (S.η_sel + (G : ℝ) ^ (-10 : ℤ)) ≤ S.ξ_sel / 2 := by
    have : (r₄ : ℝ) * (S.ξ_sel / (4 * (r₄ : ℝ))) = S.ξ_sel / 4 := by
      have : (r₄ : ℝ) ≠ 0 := by positivity
      field_simp
    linarith [mul_add (r₄ : ℝ) S.η_sel ((G : ℝ) ^ (-10 : ℤ)), S.hhsmall_eps]
  have hExt0 : ∀ Δ, Extension (child S.B_sw S.H_sel) State.step ((S.Cf P).rates S.k_sel)
      (pay (S.packets P) W) S.D₁ p_sel.val x_st 0 Δ → (𝔼 l, Δ l) ≤ S.ξ_sel / 2 := fun Δ hext => by
    have h0 := hExt 0 Δ hext
    rw [add_zero] at h0
    exact h0.trans hsmall
  have htop_le : S.D₁ + (G : ℝ) * S.H_sel + S.H_sel ≤ S.top := by
    have hg_sq : (1 : ℝ) ≤ (g : ℝ) ^ 2 := one_le_pow₀ S.hg_ge1
    have hg_cube : (1 : ℝ) ≤ ((g : ℝ) ^ 2) ^ 3 := one_le_pow₀ hg_sq
    linarith [S.ht_top_mid, S.hH_sel_pos, S.hH_sel_bound,
      show S.H_sel ≤ 2 * S.H_sel * ((g : ℝ) ^ 2) ^ 3 by nlinarith [S.hH_sel_pos]]
  have hu₁_mem : S.H_sel / 2 + ((Fintype.card (Fin (G ^ 2)) : ℝ)⁻¹ * (S.H_sel / 2)) ∈ Set.Icc 0 S.H_sel := by
    simp only [Fintype.card_fin]
    have h1 : (1 : ℝ) ≤ ((G ^ 2 : ℕ) : ℝ) := by exact_mod_cast S.hm₁.pos
    have h2 : (((G ^ 2 : ℕ) : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ h1
    have := S.hH_sel_pos
    exact ⟨by positivity, by nlinarith [S.hH_sel_pos]⟩
  obtain ⟨i_sel, hgain_raw⟩ := polar_select_fill_shift A S.B.e_rk S.D₀_res P.J₀ P.shiftFill P.bandFill
    (GridPassEnv.tauFill (B := S.B)) P.bandFill_bound P.bandFill_sep S.r_menu S.hr_menu
    (S.packets P) W S.k_sel x_st S.D₁ sw raw V₁ s₀ S.hΔ₀_nn hδ_pos S.ha_wide hx
    (by positivity) S.hH_sel_pos.le le_rfl
    (Real.exp_le_exp.mpr (by
      have hG1 : (1 : ℝ) ≤ (G : ℝ) := by have := S.hG4; exact_mod_cast (by omega : 1 ≤ G)
      exact (pow_le_pow_right₀ (by linarith only [hG1] : 1 ≤ 2 * (G : ℝ)) (by decide : 2 ≤ 3)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))))
    (NeZero.pos _) (fun _ => S.hJ_pos)
    (by
      rw [abs_of_pos S.hD₀_pos]
      have hG1 : (1 : ℝ) ≤ (G : ℝ) := by have := S.hG4; exact_mod_cast (by omega : 1 ≤ G)
      exact S.hD₀_le.trans (by nlinarith only [hG1]))
    S.hbase_sq S.ρ S.hρ_range S.hv_per_big S.hv_per_disc sw.short
    (fun l => (S.hρ_orbit (b_start + l.val * l_step)).1)
    (fun l => (S.hρ_orbit (b_start + l.val * l_step)).2.1)
    (fun l => (S.hρ_orbit (b_start + l.val * l_step)).2.2)
    htop_le (S.hρ_noise _) (fun _ => rfl)
    (fun i u d y => (hblk_val i u d y).trans (hblk_val s₀ u d y).symm)
    (fun _ => rfl) S.ξ_sel (by simpa only [Fintype.card_fin] using S.hhe)
    (by have : (r₂ : ℝ) ≠ 0 := by positivity
        have : S.H_sel ≠ 0 := S.hH_sel_pos.ne'
        have : (Module.finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := E)).ne'
        have heq : (r₂ : ℝ) * (S.H_sel * ((Module.finrank ℚ E : ℝ) * S.δ_round)) = S.ξ_sel / 4 := by
          dsimp [JointSetup.δ_round]; field_simp; unfold r₂; ring
        linarith)
    hξ_pos.le hExt0 hB_left (hB_right _ hu₁_mem)
    (fun l => (hB_right S.H_sel ⟨S.hH_sel_pos.le, le_rfl⟩ l).trans (by linarith))
  have hgain_fit :
      let b_v := fun j => (Erdos137.Price.packet hζ 1 t (V j)).B / (Module.finrank ℚ E : ℝ)
      let sz := fun τ_e => jointSizes (baseSizes E (Coordinates n_coord J_sym) b_v τ_e ∘ e_rk) (Real.exp (-S.D₀_res))
      let q₀ := fun τ_e x => graphOrder (N := Coordinates n_coord J_sym) (fun j => A.orders j τ_e x)
      ∀ L : Factor E r₂,
        IsUnit L ∧ (∀ (τ_e : E →ₐ[ℚ] ℂ) j l, ‖τ_e (L j l : E)‖ ≤ Real.exp ((2 * (G : ℝ)) ^ 2)) →
        ∀ h ∈ orderedBox r₂ S.H_sel,
        |(𝔼 l : Fin (τ + 1), mainBill h (rowRate L sz ((S.Cf P).offset p_sel (S.k_sel l)))
            (physicalJet A.m q₀ (Fintype.card (Parts X Z)) e_rk L)) -
          (𝔼 l : Fin (τ + 1), ((V₁ i_sel).split S.hΔ₀_nn).gain W x_st S.D₁ S.H_sel L h l)| ≤ ε_clean := by
    intro b_v sz q₀ L hL h hh
    have h1 := hgain_raw L hL h hh
    let bill := fun (e : Fin (rkCard J_sym n_coord) ≃
        (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym)) =>
      𝔼 l : Fin (τ+1), mainBill h
        (rowRate L (fun τ_e => jointSizes (baseSizes E (Coordinates n_coord J_sym) b_v τ_e ∘ e) (Real.exp (-S.D₀_res)))
          ((S.Cf P).offset p_sel (S.k_sel l)))
        (physicalJet A.m q₀ (Fintype.card (Parts X Z)) e L)
    change |bill e_rk - _| ≤ _
    rw [← congrArg bill S.hB_e]
    refine h1.trans (le_of_eq ?_)
    dsimp [JointSetup.ξ_sel]
    have : 2 * ((r₂ : ℝ) + 2) * 6 ≠ 0 := by positivity
    field_simp
  have hCf_offset_eq : ∀ m_val : ℕ,
      (S.Cf P).offset p_sel m_val =
        (Module.finrank ℚ E : ℝ) *
          ((𝔼 w : Rows, (S.W_0 + ∑ r : Fin G, discount rk S.D₀_res (w.1 r))) - Real.log (m_val : ℝ)) := by
    intro m_val
    unfold Menu.offset
    rw [hslope_eq.2.1 m_val, hslope_eq.1 p_sel, Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty, expect_otherWords_sum p_sel S.u₀ _ (discount_zero rk S.D₀_res),
      expect_discount rk S.D₀_res]
    ring
  -- Reserve block `res_z`, `res_p`, `res_d`, `res_base_tr`, and `hres_residual`
  let Γ_rk := GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym
  let res_z : Fin (batch G) × Rows → Y_res → Γ_rk → 𝓞 E := fun ig yr γ =>
    ∑ g' : Rows, (∏ r ∈ (Finset.univ : Finset (Fin G)).erase p_sel, x_st.mat r (ig.2.1 r) (g'.1 r)) *
      S.coordOut P a_base (resW (g', e_rk.symm γ)) (yr (g', e_rk.symm γ)) ig.1
  have res_z_typed : ∀ ig, A_res.Typed (Cut.full S.J).J (res_z ig) := fun ig y₁ y₂ hy => funext fun γ =>
    Finset.sum_congr rfl fun g' _ => congrArg (_ * ·)
      ((((detTapeFleet (S.tape P a_base (resW (g', e_rk.symm γ))) S.F_impl S.hs₀).typed PUnit.unit).post
        (fun v => v ig.1)) (hy (g', e_rk.symm γ)))
  let m_res := subWidth r₄ p_sel rk
  let res_p : ℕ → Word m_res → ℝ := fun m_val =>
    expected (subFactors p_sel x_st) (subLedger p_sel θ_res (S.Cf P) a_base)
      (S.Cf P).N (S.Cf P).r (subScales p_sel θ_res (S.Cf P) a_base) m_val
  let res_d : Word m_res → ℝ := Varying.depth S.D₁ (subStep p_sel x_st.step)
  let res_base_tr : ℝ :=
    (∑ w : Word m_res, coordBase (S.tape P a_base (subLift p_sel θ_res w)) S.F_impl S.hs₀) /
      ((batch G : ℝ) * (Fintype.card (Word m_res) : ℝ) * S.J.mass)
  have hres_p_jump : ∀ s' m' w,
      res_p s' w - res_p m' w = (Module.finrank ℚ E : ℝ) * (Real.log (m' : ℝ) - Real.log (s' : ℝ)) := by
    intro s' m' w
    dsimp [res_p]; unfold expected
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    have : ∀ τ_e : E →+* ℂ,
        (Real.log ((S.Cf P).r τ_e) + (∑ u, gamma (subFactors p_sel x_st) (subScales p_sel θ_res (S.Cf P) a_base) τ_e u (w u)) - Real.log (s' : ℝ)) -
        (Real.log ((S.Cf P).r τ_e) + (∑ u, gamma (subFactors p_sel x_st) (subScales p_sel θ_res (S.Cf P) a_base) τ_e u (w u)) - Real.log (m' : ℝ)) =
        Real.log (m' : ℝ) - Real.log (s' : ℝ) := fun _ => by ring
    simp_rw [this, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  have hres_d_avg :
      (∑ ig : Fin (batch G) × Rows,
        (Cut.full S.J).J.mass * laneBase (m := fun _ : Fin G => r₄) p_sel S.u₀ S.D₁ x_st.step ig.2) =
      ((batch G : ℝ) * (Fintype.card Rows : ℝ) * S.J.mass) * 𝔼 w, res_d w := by
    rw [← Fintype.expect_equiv (subLanes p_sel S.u₀) (fun z => res_d (subLanes p_sel S.u₀ z)) _ (fun _ => rfl)]
    have hpt : ∀ z : Rows × Fin rk, res_d (subLanes p_sel S.u₀ z) =
        laneBase (m := fun _ : Fin G => r₄) p_sel S.u₀ S.D₁ x_st.step z.1 :=
      fun z => subDepth_subLanes p_sel S.u₀ x_st.step S.D₁ z.1 z.2
    simp_rw [hpt]
    rw [← Finset.univ_product_univ (α := Rows) (β := Fin rk), Finset.expect_product]
    simp only [Finset.expect_const Finset.univ_nonempty,
      Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.sum_prod_type,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hr_ne : (Fintype.card Rows : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hr_ne]
    rw [Fintype.card_fin]
    change S.J.mass * (batch G : ℝ) * _ = _
    ring
  have hres_residual : ∀ i_idx < τ + 1 + a_step,
      |residualCost W res_base (fun ig => (res_z_typed ig).mono (Cut.full S.J).le)
        (fun ig => laneBase (m := fun _ : Fin G => r₄) p_sel S.u₀ S.D₁ x_st.step ig.2)
        S.top res_p res_d res_base_tr
        ((batch G : ℝ) * (Fintype.card Rows : ℝ) * S.J.mass)
        (S.k_full i_idx)| ≤ (G : ℝ) := by
    intro i_idx hi_idx
    have hvar := S.subslice_variation (D_base := S.D₁) P W p_sel x_st hx p_sel.isLt (hfill_basal s₀)
      (by unfold r₄Card r₂Card; omega) θ_res hi_idx
      (by dsimp only [JointSetup.D₁, JointSetup.H_sel]; linarith only [S.hD_lvl_half, S.hH_sel_bound, le_max_left (1:ℝ) H_req])
      (by dsimp only [JointSetup.D₁, JointSetup.H_sel, JointSetup.top]; linarith only [S.ht_top_mid, S.hH_sel_bound, le_max_left (1:ℝ) H_req])
    dsimp only at hvar
    have hsub_eq : ∀ d : Rows × Fin rk, subLift p_sel θ_res (subLanes p_sel S.u₀ d) = resW d :=
      fun d => subLift_subLanes p_sel S.u₀ θ_res d.1 d.2
    have hcost_eq : W.C.cost (res_base + footing (fun ig => (res_z_typed ig).mono (Cut.full S.J).le)
          (fun ig => laneBase (m := fun _ : Fin G => r₄) p_sel S.u₀ S.D₁ x_st.step ig.2) S.top (S.k_full i_idx)) =
        W.C.cost (pack (subFactors p_sel x_st) (fun _ => Cut.full S.J)
          (fun u => subForm (fun w => S.coordY P a_base (subLift p_sel θ_res w))
            (fun w y => S.coordOut P a_base (subLift p_sel θ_res w) y u))
          (htyped_sub a_base rk θ_res)
          (testPi (A := fun w => S.coordEnv P a_base (subLift p_sel θ_res w))
            fun w => coordFullTest (S.tape P a_base (subLift p_sel θ_res w)) S.F_impl S.hs₀ S.top (S.k_full i_idx))
          res_d) := by
      let d_l := fun ig : Fin (batch G) × Rows => laneBase (m := fun _ : Fin G => r₄) p_sel S.u₀ S.D₁ x_st.step ig.2
      refine (Erdos137.FinalPlan.cost_foot W res_base (res_mod (S.k_full i_idx)) e_rk
          (fun _ => Cut.full S.J) res_z (fun ig => (res_z_typed ig).mono (Cut.full S.J).le)
          d_l S.top (S.k_full i_idx) ?_).trans ?_
      · intro v κ L
        have hmr := mod_res_read_eq_stamp_of_isUnit (E := E) (A₂ := A_res) (d_w := r₄)
          (p := p_sel) (t := S.u₀) (Γ_t := Γ_rk) x_st.mat (fun r _ => (hx.test r).unit)
          (b := batch G) (fun _ => Cut.full S.J)
          (fun u g' γ yr => S.coordOut P a_base (resW (g', e_rk.symm γ)) (yr (g', e_rk.symm γ)) u)
          (fun u g' γ => by
            have hh : A_res.Typed (Cut.full S.J).J
                (fun yr => S.coordOut P a_base (resW (g', e_rk.symm γ)) (yr (g', e_rk.symm γ)) u) :=
              fun _ _ hy => (((detTapeFleet (S.tape P a_base (resW (g', e_rk.symm γ))) S.F_impl S.hs₀).typed PUnit.unit).post
                (fun v => v u)) (hy (g', e_rk.symm γ))
            exact hh.mono (Cut.full S.J).le)
          (z := res_z) (fun ig => (res_z_typed ig).mono (Cut.full S.J).le)
          (fun u g_r yr γ => rfl) (S.k_full i_idx) S.top L
        refine (congrArg (fun t : Test E A_res => t.read L) ?_).trans hmr
        unfold res_mod testPi coordModTest
        simp only [map_sum, Test.tap, Test.pull_run, Cmd.pull, Tap.pull]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g' _ => ?_
        refine Fintype.sum_equiv e_rk _ _ fun j => ?_
        refine congrArg (fun z => Test.run (.tap z) S.top) (Tap.ext rfl (funext fun yr => ?_) rfl)
        exact congrArg (fun j' : Fin rk => S.coordOut P a_base (resW (g', j')) (yr (g', j')) u)
          (e_rk.symm_apply_apply j).symm
      · have hp := pack_sub_cost p_sel S.u₀ θ_res x_st
          (S.coordY P a_base) (S.coordEnv P a_base)
          (fun q => coordFullTest (S.tape P a_base q) S.F_impl S.hs₀ S.top (S.k_full i_idx))
          (fun _ : Fin (batch G) => Cut.full S.J) (fun u q y => S.coordOut P a_base q y u)
          (htyped_sub a_base rk θ_res)
          resW (funext hsub_eq) (Equiv.refl Y_res) (isIso_refl A_res)
          (res_base + res_mod (S.k_full i_idx)) (by
            unfold res_base res_mod
            rw [testPi_add]
            exact (test_pull_id _ _).symm)
          (fun ig j y => res_z ig y (e_rk j))
          (fun ig j => ((res_z_typed ig).mono (Cut.full S.J).le).post (fun z => z (e_rk j)))
          (fun u g' j y => by
            unfold res_z
            refine Finset.sum_congr rfl fun h _ => congrArg (_ * ·) ?_
            exact congrArg (fun j' : Fin rk => S.coordOut P a_base (resW (h, j')) (y (h, j')) u)
              (e_rk.symm_apply_apply j))
          W S.D₁ 0
        rw [add_zero] at hp
        exact hp
    have hcard_Γ : Nat.card Γ_rk = rk := by rw [Nat.card_eq_fintype_card]
    have hcard_w : (Fintype.card (Word m_res) : ℝ) = (Fintype.card Rows : ℝ) * (rk : ℝ) := by
      rw [← Fintype.card_congr (subLanes p_sel S.u₀), Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hrk_pos : (0 : ℝ) < (rk : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have hsc_pos : 0 < (batch G : ℝ) * (Fintype.card Rows : ℝ) * S.J.mass :=
      mul_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos _)) (Nat.cast_pos.mpr Fintype.card_pos)) S.hJ_pos
    have hrc_eq : residualCost W res_base (fun ig => (res_z_typed ig).mono (Cut.full S.J).le)
          (fun ig => laneBase (m := fun _ : Fin G => r₄) p_sel S.u₀ S.D₁ x_st.step ig.2)
          S.top res_p res_d res_base_tr
          ((batch G : ℝ) * (Fintype.card Rows : ℝ) * S.J.mass) (S.k_full i_idx) =
        (rk : ℝ) * discrepancy (res_p (S.k_full i_idx))
          (measured (subFactors p_sel x_st) (fun _ => Cut.full S.J)
            (fun u => subForm (fun w => S.coordY P a_base (subLift p_sel θ_res w))
              (fun w y => S.coordOut P a_base (subLift p_sel θ_res w) y u)) (htyped_sub a_base rk θ_res)
            (testPi (A := fun w => S.coordEnv P a_base (subLift p_sel θ_res w)) fun w => coordFullTest (S.tape P a_base (subLift p_sel θ_res w)) S.F_impl S.hs₀ S.top (S.k_full i_idx))
            W S.J.mass (res_base_tr + S.top * ((Module.finrank ℚ E : ℝ) * Real.log (S.k_full i_idx : ℝ))))
          res_d := by
      unfold residualCost trend discrepancy Calibration.measured
      rw [hcost_eq, hcard_Γ, hcard_w]
      have hb_ne : (batch G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.hn_kit.out
      have hr_ne : (Fintype.card Rows : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hJ_ne : S.J.mass ≠ 0 := S.hJ_pos.ne'
      field_simp [hrk_pos.ne', hsc_pos.ne', hb_ne, hr_ne, hJ_ne]
      ring
    rw [hrc_eq, abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left hvar hrk_pos.le).trans S.hres_rem
  have hd₀_b : ∀ r_ow : Rows,
      0 ≤ laneBase (m := fun _ : Fin G => r₄) p_sel S.u₀ S.D₁ x_st.step r_ow ∧
      laneBase (m := fun _ : Fin G => r₄) p_sel S.u₀ S.D₁ x_st.step r_ow ≤ 2 * (G : ℝ) ^ 6 := fun r_ow => by
    have hlb := Half.lane_bounds (n := r₂) p_sel S.u₀ x_st hx (by positivity : 0 ≤ S.D₁) r_ow
    refine ⟨hlb.1, hlb.2.trans ?_⟩
    have hH : S.H_sel ≤ (G : ℝ) ^ 5 := by linarith only [S.hH_sel_bound, S.hH_sel_pos]
    have hG1 : (1 : ℝ) ≤ (G : ℝ) := by have := S.hG4; exact_mod_cast (by omega : 1 ≤ G)
    unfold JointSetup.D₁
    linarith only [mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α:=ℝ) G),
      pow_le_pow_right₀ hG1 (by decide : 5 ≤ 6)]
  exact ⟨{
    sw := sw
    hsw_v := rfl
    p_sel := p_sel
    x_st := x_st
    hx := hx
    hd₀_nn := fun r_ow => (hd₀_b r_ow).1
    hd₀_le := fun r_ow => (hd₀_b r_ow).2
    i_sel := i_sel
    raw := raw
    s₀ := s₀
    Y_main := Y_main
    Y_res := Y_res
    Y_blank := Y_blank
    A_main := A_main
    A_res := A_res
    A_blank := A_blank
    hY_main_eq := rfl
    hY_res_eq := rfl
    hY_blank_eq := rfl
    hmain_same := hmain_same
    hres_tape_eq := hres_tape_eq
    hblank_tape_eq := hblank_tape_eq
    V₁ := V₁
    S_main := S_main
    res_base := res_base
    res_base_pure := testPi_pure _ fun d => coordMarkerTest_pure (S.tape P a_base (resW d)) S.F_impl S.hs₀
    res_mod := res_mod
    hA_main_iso := isIso_refl _
    hA_res_iso := isIso_refl _
    hS_main_eq := fun _ _ => (test_pull_id _ _).symm
    hres_base_eq := (test_pull_id _ _).symm
    hres_mod_eq := fun _ => (test_pull_id _ _).symm
    T_blank := T_blank
    hV₁_S := fun _ _ => rfl
    hV₁_T := fun _ _ => rfl
    hV₁_active_main := hact_main
    hV₁_active_res := hact_res
    hV₁_blank := hact_blank
    hgain_fit := hgain_fit
    hCf_offset_eq := hCf_offset_eq
    res_z := res_z
    res_z_typed := res_z_typed
    hres_z_eq := fun _ _ _ _ => rfl
    res_p := res_p
    res_d := res_d
    res_base_tr := res_base_tr
    hres_p_jump := hres_p_jump
    hres_d_avg := hres_d_avg
    hres_residual := hres_residual
  }⟩
end
end Erdos137.FinalPlan
