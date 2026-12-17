import UpFinalJointRate
import UpFinalJointFlat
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
/-! ## Section 5: Sub-Slice Variation, `JointSelection`, and `joint_polar_selection` -/
namespace JointSetup
section SubSliceSelection
variable {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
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
include S
/-- Raw packet construction for any prefix-power family indexed by `Λ` with indices `< τ + 1 + a_step`. -/
def mkRawPacketShift (P : GridPassEnv S.B) {Λ : Type} (idx : Λ → ℕ)
    (hidx : ∀ l, idx l < τ + 1 + a_step) (a : History G (Fin (G ^ 2))) :
    haveI : Nonempty (Parts X Z) := parts_nonempty X Z
    haveI : NeZero (batch G) := S.hn_kit
    haveI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
    RawPacketShift (S.Cf P) (fun l => S.k_full (idx l))
      (globalPackets S.init₀ P.jointPasses (fun _ => S.F_impl) S.hs₀
        (fun _ => Cut.full S.J) (fun _ => le_rfl) (fun l => S.k_full (idx l)) S.top S.J.mass 0)
      (S.mkSweepScale P idx hidx) a S.Δ₀_shift := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  letI : NeZero (batch G) := S.hn_kit
  letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
  exact globalPackets_jointPasses_rawPacketShift P S.r_kit hz_eq S.hN le_rfl S.hη_lt
    S.F_impl rfl S.top S.htop_Hf S.htop_em S.hpad_z S.hRp_nn S.hR_s S.hR_a
    S.a₀ S.b₀ (fun _ => Cut.full S.J) (fun _ => rfl) (fun l => S.k_full (idx l))
    S.J.mass 0 S.hJ_pos rfl S.D₀_res S.r_menu S.hr_menu
    (S.mkSweepScale P idx hidx) (by change S.v_per.resPrime = S.B.p none; rw [congrFun S.hB_p none]; exact S.hv_per_p) a
    (fun τ_e q => by
      rw [S.hamount_exact q]
      dsimp only [r_menu]
      rw [Real.log_exp]
      linarith [S.hsmall_exp τ_e])
/-- Per-coordinate uniform endpoint error for any filled history `a` and prefix index `< τ + 1 + a_step`. -/
theorem single_coord_uniform (P : GridPassEnv S.B) (W : WindowPrice.System E)
    {i_fill : ℕ} (hi_fill : i_fill ≤ G) {a : History G (Fin (G ^ 2))} (ha : Filled i_fill a)
    {i_idx : ℕ} (hi_idx : i_idx < τ + 1 + a_step)
    (q : Fin G → Fin (r₄Card J_sym n_coord)) {s_val : ℝ} (hs_mem : s_val ∈ Set.Icc 0 S.top) :
    let u := S.tape P a q
    let A_q := S.W_0 + ∑ r : Fin G, discount (rkCard J_sym n_coord) S.D₀_res (q r)
    |(W.C.cost (coordFullTest u S.F_impl S.hs₀ S.top (S.k_full i_idx) +
        coordModTest u S.F_impl S.hs₀ s_val 0) - coordBase u S.F_impl S.hs₀) /
        ((batch G : ℝ) * S.J.mass) -
      S.top * ((Module.finrank ℚ E : ℝ) * Real.log (S.k_full i_idx : ℝ)) -
      s_val * ((Module.finrank ℚ E : ℝ) * (A_q - Real.log (S.k_full i_idx : ℝ)))| ≤
      S.δ_sub := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  letI : NeZero (batch G) := S.hn_kit
  letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
  letI : NeZero (S.k_full i_idx) := Carry.prefix_ne T b_start l_step i_idx
  intro u A_q
  have hAq_eq : Pool.amount S.v_kit T_kit (batch G) (S.denom * S.d_kit) (S.denom * S.a₀ q) (S.denom * S.b₀ q) = A_q :=
    S.hamount_exact q
  have hlog_eq : S.r_kit.ctx.logSize (poolKit_fullExtent S.r_kit (S.a₀ q) (S.b₀ q)) =
      (Module.finrank ℚ E : ℝ) * ((batch G : ℝ) * A_q) := by
    rw [multiLeaf_amount_eq_logSize, hAq_eq]
  have ht_top_ge : S.top ≤ S.B.t_top := by
    rw [S.hB_top]; exact pow_le_pow_right₀ (by have := S.hG4; exact_mod_cast (by omega : 1 ≤ G)) (by decide)
  have hm_top : ∀ i, S.top ≤ u.top i :=
    coordTape_top_ge (S.init₀ q) (multiLeafInitTape_empty S.r_kit S.f_sec S.B.t_top S.a₀ S.b₀ q)
      (coordSeq P.jointPasses a q) ht_top_ge
  have hall_le : u.allowance S.F_impl (pairProj (Parts X Z) (batch G)) ≤
      (batch G : ℝ) * S.J.mass * (G : ℝ) ^ (-10 : ℤ) := by
    have ha1 := P.coordTape_allowance_le S.r_kit S.hC_kit_pos.le hz_eq (etaCirc G)
      (heightCirc G) (ellCirc G) S.hN (heightCirc_nonneg G) (ellCirc_nonneg G)
      S.a₀ S.b₀ S.hRp_nn (by positivity) S.hR_s S.hR_a S.hamount_le_G41 a q
    dsimp only at ha1
    have hρ := S.hρ_allow
    dsimp only at hρ
    rw [div_le_iff₀ S.hJ_pos] at hρ
    refine ha1.trans ?_
    calc (batch G : ℝ) * _ ≤ (batch G : ℝ) * ((G : ℝ) ^ (-10 : ℤ) * S.J.mass) :=
          mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg _)
      _ = (batch G : ℝ) * S.J.mass * (G : ℝ) ^ (-10 : ℤ) := by ring
  have h0 : W.C.cost (coordFullTest u S.F_impl S.hs₀ S.top (S.k_full i_idx)) ≤
      coordBase u S.F_impl S.hs₀ + (batch G : ℝ) * S.J.mass *
        (S.top * ((Module.finrank ℚ E : ℝ) * Real.log (S.k_full i_idx : ℝ)) + (G : ℝ) ^ (-10 : ℤ)) := by
    have hs0 := single_at_zero W u S.F_impl S.hs₀ S.htop_pos.le (fun i => S.htop_pos.le.trans (hm_top i))
      (NeZero.pos (S.k_full i_idx))
    linarith
  have ht1 : W.C.cost (coordMarkerTest u S.F_impl S.hs₀ + coordModTest u S.F_impl S.hs₀ S.top 0) ≤
      coordBase u S.F_impl S.hs₀ + (batch G : ℝ) * S.J.mass *
        (S.top * ((Module.finrank ℚ E : ℝ) * A_q) + (G : ℝ) ^ (-10 : ℤ)) := by
    have hst := single_at_top W u S.F_impl S.hs₀ S.htop_pos.le hm_top
      (by simpa [levelTop] using S.htop_Hf)
      (fun M_m => coordTape_paid_leaves_ub S.init₀ P.jointPasses a q
        (multiLeafInitTape_empty S.r_kit S.f_sec S.B.t_top S.a₀ S.b₀ q) M_m S.htop_pos.le
        (initTape_leaves_ub S.r_kit hz_eq (etaCirc G) S.hN S.B.t_top S.a₀ S.b₀ q M_m S.htop_pos.le))
    rw [hlog_eq] at hst
    linarith
  have hmid0 := single_empty_at_mid S.r_kit S.F₀ S.hf_sec_mass S.B.t_top S.a₀ S.b₀ q
    (coordA_pos _ _ _ _ _ q) (Nat.succ_pos _) W S.hJ_pos S.htop_pos.le (by positivity)
    (etaCirc_pos G).le (by have := S.hJ_pos; have := NeZero.pos (batch G); have := S.hG4; positivity)
    (S.hs_open_cond q) S.hs_open_Hf (S.hδ_open_le q) (S.k_full i_idx)
    (S.hprefix_dvd i_idx hi_idx q)
  rw [hAq_eq] at hmid0
  have hstep_le : ∀ (p_site : Fin G) (a' : History G (Fin (G ^ 2))), Filled p_site.val a' →
      ∀ s' q', total S.F_impl (S.tape P a' q') (P.jointPasses p_site s' (q' p_site)) ≤
        (G : ℝ) ^ (-10 : ℤ) * ((batch G : ℝ) * S.J.mass) := by
    intro p_site a' hf s' q'
    exact (P.coordTape_step_total_le S.r_kit S.hC_kit_pos.le hz_eq (etaCirc G)
      (heightCirc G) (ellCirc G) S.hN (heightCirc_nonneg G) (ellCirc_nonneg G)
      (by rw [S.hB_top]; positivity) S.a₀ S.b₀ S.hRp_nn (by positivity) S.hR_s S.hR_a
      S.hamount_le_G41 hf s' q').trans
      (mul_le_mul_of_nonneg_right S.hϵ_quote (mul_nonneg (Nat.cast_nonneg _) S.hJ_pos.le))
  have hst_mid := single_step_mid_le S.init₀ P.jointPasses S.F_impl S.hs₀ W
    (by rw [S.hB_top]; positivity) S.htop_pos.le S.htop_pos.le S.htop_Hf
    (by simpa [levelTop] using le_rfl)
    (fun l _ k' hpow => by
      have hd := portion_depth_le_partsDepthBound l hpow
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) S.htop_pos.le).trans S.htop_em)
    (S.k_full i_idx) (fun r s' i' => Or.inr (S.jointPasses_legal_prefix P r s' i' hi_idx))
    hstep_le (by positivity) S.hJ_pos.le q hi_fill ha
  have hi_r : (i_fill : ℝ) ≤ (G : ℝ) := by exact_mod_cast hi_fill
  have hmid : coordBase u S.F_impl S.hs₀ + (batch G : ℝ) * S.J.mass *
      ((S.top / 2) * ((Module.finrank ℚ E : ℝ) * (A_q + Real.log (S.k_full i_idx : ℝ))) -
        ((G : ℝ) ^ (-10 : ℤ) + (G : ℝ) * (G : ℝ) ^ (-10 : ℤ))) ≤
      W.C.cost (coordFullTest u S.F_impl S.hs₀ S.top (S.k_full i_idx) +
        coordModTest u S.F_impl S.hs₀ (S.top / 2) 0) := by
    have hsc_nn : 0 ≤ (batch G : ℝ) * S.J.mass := mul_nonneg (Nat.cast_nonneg _) S.hJ_pos.le
    have : (i_fill : ℝ) * ((G : ℝ) ^ (-10 : ℤ) * ((batch G : ℝ) * S.J.mass)) ≤
        (G : ℝ) * ((G : ℝ) ^ (-10 : ℤ) * ((batch G : ℝ) * S.J.mass)) :=
      mul_le_mul_of_nonneg_right hi_r (mul_nonneg (by positivity) hsc_nn)
    dsimp only at hmid0 hst_mid
    linarith
  exact single_uniform_error W u S.F_impl S.hs₀ S.hJ_pos S.htop_pos (by positivity) h0 ht1 hmid hs_mem
set_option maxHeartbeats 1350000 in
/-- Uniform sub-slice variation bound for any `n_sub ≤ r₄` and `θ : Fin n_sub → Fin r₄`. -/
theorem subslice_variation (P : GridPassEnv S.B) (W : WindowPrice.System E)
    (p_sel : Fin G) (x_st : State E (Fin (G ^ 2)) G (r₄Card J_sym n_coord))
    (hx : Valid S.B_sw S.H_sel p_sel.val x_st)
    {i_fill : ℕ} (hi_fill : i_fill ≤ G) {a : History G (Fin (G ^ 2))} (ha : Filled i_fill a)
    {n_sub : ℕ} [NeZero n_sub] (hn_le : n_sub ≤ r₄Card J_sym n_coord)
    (θ : Fin n_sub → Fin (r₄Card J_sym n_coord))
    {i_idx : ℕ} (hi_idx : i_idx < τ + 1 + a_step)
    {D_base : ℝ}
    (hD_lo : 2 * S.H_sel * ((g : ℝ) ^ 2) ^ 3 ≤ D_base)
    (hD_hi : D_base + (G : ℝ) * S.H_sel + 2 * S.H_sel * ((g : ℝ) ^ 2) ^ 3 ≤ S.top) :
    letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
    let m_sub := subWidth (r₄Card J_sym n_coord) p_sel n_sub
    let Y_w : Word m_sub → Type := fun w => S.coordY P a (subLift p_sel θ w)
    letI : ∀ w : Word m_sub, Fintype (Y_w w) := fun _ => Fintype.ofFinite _
    letI : Fintype (∀ w : Word m_sub, Y_w w) := Fintype.ofFinite _
    let A_w : Env (∀ w, Y_w w) := Env.pi fun w => S.coordEnv P a (subLift p_sel θ w)
    let c_u : Fin (batch G) → Cut := fun _ => Cut.full S.J
    let Φ_u : Fin (batch G) → (Word m_sub → 𝓞 E) →ₗ[𝓞 E] ((∀ w, Y_w w) → 𝓞 E) :=
      fun u => subForm Y_w (fun w y => S.coordOut P a (subLift p_sel θ w) y u)
    let hΦ : ∀ u w, A_w.Typed (c_u u).J (datum (m := m_sub) (Φ_u u) w) :=
      fun u w => by
        have hsing : datum (m := m_sub) (Φ_u u) w = fun y => S.coordOut P a (subLift p_sel θ w) (y w) u :=
          funext fun y => Trial.single _ w y
        rw [hsing]
        intro y₁ y₂ hy
        exact (((detTapeFleet (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀).typed PUnit.unit).post
          (fun v => v u)) (hy w)
    let T_sub : Test E A_w :=
      testPi (A := fun w => S.coordEnv P a (subLift p_sel θ w))
        fun w => coordFullTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ S.top (S.k_full i_idx)
    let b_sub : ℝ :=
      (∑ w : Word m_sub, coordBase (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀) /
        ((batch G : ℝ) * (Fintype.card (Word m_sub) : ℝ) * S.J.mass) +
      S.top * ((Module.finrank ℚ E : ℝ) * Real.log (S.k_full i_idx : ℝ))
    let p_sub := expected (subFactors p_sel x_st) (subLedger p_sel θ (S.Cf P) a)
      (S.Cf P).N (S.Cf P).r (subScales p_sel θ (S.Cf P) a) (S.k_full i_idx)
    let f_sub := measured (subFactors p_sel x_st) c_u Φ_u hΦ T_sub W S.J.mass b_sub
    let d_sub := Varying.depth D_base (subStep p_sel x_st.step)
    |discrepancy p_sub f_sub d_sub| ≤ (4 * S.H_sel + 6) * (g : ℝ) ^ 7 := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  letI : NeZero (batch G) := S.hn_kit
  letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
  letI : NeZero (S.k_full i_idx) := Carry.prefix_ne T b_start l_step i_idx
  intro m_sub Y_w A_w c_u Φ_u hΦ T_sub b_sub p_sub f_sub d_sub
  letI : ∀ w : Word m_sub, Fintype (Y_w w) := fun _ => Fintype.ofFinite _
  letI : ∀ w : Word m_sub, Nonempty (Y_w w) := fun w =>
    (detTapeFleet (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀).work.ne
  letI : Fintype (∀ w : Word m_sub, Y_w w) := Fintype.ofFinite _
  let Cf := S.Cf P
  let M_s := subFactors (n_sub := n_sub) p_sel x_st
  let R_s := subLedger p_sel θ Cf a
  let S_s := subScales p_sel θ Cf a
  let sw := S.mkSweepScale P (fun _ : PUnit.{1} => i_idx) (fun _ => hi_idx)
  let raw := S.mkRawPacketShift P (fun _ : PUnit.{1} => i_idx) (fun _ => hi_idx) a
  have hM_unit : ∀ q, IsUnit (M_s q) := subFactors_unit p_sel hx
  have hM_small : ∀ q i (τ_e : E →ₐ[ℚ] ℂ) j, ‖τ_e (M_s q i j : E)‖ ≤ S.B_sw :=
    subFactors_small p_sel hx S.hB_sw_ge1 S.hH_sel_pos.le
  have hsound : Sound M_s R_s Cf.N S.v_per S.B_sw :=
    ⟨hM_unit, S.hB_sw_ge1, hM_small,
      fun q => lt_of_le_of_lt (pow_le_pow_right₀ (by linarith [S.hB_sw_ge1])
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) (subWidth_le p_sel hn_le q))))
        S.hv_per_big,
      S.hv_per_disc, sw.short, fun u hu s hs j => Cf.order a u hu s hs _⟩
  have hS_pos : ∀ τ_e q j, 0 < S_s τ_e q j := fun τ_e q j => Cf.scale_pos a τ_e q _
  have hwide_s : ∀ τ_e q j, invCap E (m_sub q) S.B_sw * ((m_sub q : ℝ) * S.D_sw q) ≤ S_s τ_e q j :=
    fun τ_e q j => by
      have hm := invCap_mono_mul E (subWidth_le p_sel hn_le q) S.hB_sw_ge1
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hm (S.hD_sw_pos q).le).trans
        (by rw [mul_assoc]; exact Cf.wide a S.D_sw sw.wide τ_e q _)
  have hwide : ∀ τ_e (w : Word m_sub),
      sw.noise * (S.k_full i_idx : ℝ) ≤ size (shiftR Cf.r S.Δ₀_shift) (lengthAt M_s S_s) τ_e w :=
    tensor_lower M_s S_s hM_unit S.hB_sw_ge1 hM_small hS_pos (shiftR Cf.r S.Δ₀_shift)
      (shiftR_pos Cf.r Cf.pos S.Δ₀_shift) S.D_sw (fun q => (S.hD_sw_pos q).le) hwide_s
      (fun τ_e => (sw.room PUnit.unit τ_e).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (Cf.pos τ_e).le (Real.one_le_exp (div_nonneg S.hΔ₀_nn (Nat.cast_nonneg _))))
        (Finset.prod_nonneg fun q _ => (S.hD_sw_pos q).le)))
  have hT_pure : T_sub.Pure := testPi_pure _ fun w =>
    coordFullTest_pure (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ S.top (S.k_full i_idx)
  have hsteps : ∀ q (j : Fin (m_sub q)), subStep (n_sub := n_sub) p_sel x_st.step q j ∈ Set.Icc 0 S.H_sel :=
      fun q j => by
    unfold subStep; split_ifs; exact ⟨le_rfl, S.hH_sel_pos.le⟩; exact (hx.test q).box.2 _
  have hanti : ∀ q, Antitone (subStep (n_sub := n_sub) p_sel x_st.step q) := fun q j₁ j₂ hj => by
    unfold subStep; split_ifs; exact le_rfl; exact (hx.test q).box.1 hj
  have hfees : ∀ w : Word m_sub, |p_sub w| ≤ S.cap := fun w => by
    change |expected M_s R_s Cf.N Cf.r S_s (S.k_full i_idx) w| ≤ S.cap
    rw [separate_rates]
    have hq_le : ∀ q : Fin G, |localRate M_s R_s Cf.N S_s q (w q)| ≤
        ((Module.finrank ℚ E : ℝ) * |Real.log (S.D_sw ⟨0, by have := S.hG4; omega⟩)| +
          (r₄Card J_sym n_coord : ℝ) * ((S.N_menu : ℝ) *
            (((G ^ 2 : ℕ) : ℝ) * (Fintype.card Gal(E/ℚ) : ℝ) * meshMaxVol A +
              (Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) : ℝ) * S.R_p))) +
        (r₄Card J_sym n_coord : ℝ) * (Module.finrank ℚ E : ℝ) * S.D₀_res +
        (r₄Card J_sym n_coord : ℝ) *
          ((Module.finrank ℚ E : ℝ) * |Real.log (S.D_sw ⟨0, by have := S.hG4; omega⟩)| +
            (r₄Card J_sym n_coord : ℝ) * ((S.N_menu : ℝ) *
              (((G ^ 2 : ℕ) : ℝ) * (Fintype.card Gal(E/ℚ) : ℝ) * meshMaxVol A +
                (Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) : ℝ) * S.R_p))) := by
      intro q
      by_cases hqp : q = p_sel
      · subst q
        have hMp : M_s p_sel = 1 := dif_pos rfl
        have hlr : localRate M_s R_s Cf.N S_s p_sel (w p_sel) =
            (Module.finrank ℚ E : ℝ) * discount (rkCard J_sym n_coord) S.D₀_res (subLiftAt p_sel θ p_sel (w p_sel)) := by
          have h₁ : localRate M_s R_s Cf.N S_s p_sel (w p_sel) =
              ∑ τ_e : E →+* ℂ, Cf.weight τ_e p_sel (subLiftAt p_sel θ p_sel (w p_sel)) :=
            rate_sub_one Cf a (subLiftAt p_sel θ) M_s p_sel hMp (w p_sel)
          refine h₁.trans ?_
          change (∑ _ : E →+* ℂ, discount (rkCard J_sym n_coord) S.D₀_res
            (subLiftAt p_sel θ p_sel (w p_sel))) = _
          rw [Finset.sum_const,Finset.card_univ,Embeddings.card,nsmul_eq_mul]
        rw [hlr, abs_mul, Nat.abs_cast]
        have hd_abs : |discount (rkCard J_sym n_coord) S.D₀_res (subLiftAt p_sel θ p_sel (w p_sel))| ≤ S.D₀_res :=
          abs_le.mpr ⟨(discount_bounds _ S.hD₀_pos.le _).1, (discount_bounds _ S.hD₀_pos.le _).2.trans S.hD₀_pos.le⟩
        have hr4_1 : (1 : ℝ) ≤ (r₄Card J_sym n_coord : ℝ) := by exact_mod_cast NeZero.pos (r₄Card J_sym n_coord)
        have hfr_nn : 0 ≤ (Module.finrank ℚ E : ℝ) * |Real.log (S.D_sw ⟨0, by have := S.hG4; omega⟩)| +
            (r₄Card J_sym n_coord : ℝ) * ((S.N_menu : ℝ) *
              (((G ^ 2 : ℕ) : ℝ) * (Fintype.card Gal(E/ℚ) : ℝ) * meshMaxVol A +
                (Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) : ℝ) * S.R_p)) := by
          have := meshMaxVol_nonneg A; have := S.hRp_nn; positivity
        have e1 := mul_le_mul_of_nonneg_left hd_abs (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E))
        have e2' := mul_le_mul_of_nonneg_right hr4_1
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E)) S.hD₀_pos.le)
        have e3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (r₄Card J_sym n_coord)) hfr_nn
        linarith only [e1, e2', e3, hfr_nn]
      · have hqw : m_sub q = r₄Card J_sym n_coord := subWidth_off _ p_sel n_sub q hqp
        have heq := localRate_congr_width M_s x_st.mat R_s (Cf.ledger a) S_s (Cf.scale a) Cf.N q hqw
          (fun a' b' => by dsimp only [M_s, subFactors]; rw [dif_neg hqp]; rfl)
          (fun τ_e a' => by dsimp only [S_s, subScales, subLiftAt]; rw [dif_neg hqp])
          rfl rfl (fun _ => rfl) (fun _ _ => rfl)
          (fun u hu s a' => by
            dsimp only [R_s, subLedger, subLiftAt]
            have hne : Cf.R.pos u ≠ p_sel := hu.symm ▸ hqp
            rw [dif_neg hne]; rfl)
          (w q)
        rw [heq]
        refine (Cf.rate_bound a x_st.mat S.D_sw (fun r => (hx.test r).unit) S.hB_sw_ge1
          (fun r => (hx.test r).small) S.hD_sw_pos sw.wide q ((w q).cast hqw)).trans ?_
        have hcr := maxCredit_markedFill_le P S.D₀_res S.r_menu S.hr_menu
          (S.hR_s (Fin.last (Fintype.card J_sym))) q
        let fr_abs := (Module.finrank ℚ E : ℝ) * |Real.log (S.D_sw ⟨0, by have := S.hG4; omega⟩)| +
            (r₄Card J_sym n_coord : ℝ) * ((S.N_menu : ℝ) *
              (((G ^ 2 : ℕ) : ℝ) * (Fintype.card Gal(E/ℚ) : ℝ) * meshMaxVol A +
                (Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) : ℝ) * S.R_p))
        have hfr : |Cf.floorRate S.D_sw q| ≤ fr_abs := by
          unfold Menu.floorRate
          refine (abs_sub _ _).trans (add_le_add (by rw [abs_mul, Nat.abs_cast]) ?_)
          rw [abs_mul, Nat.abs_cast, abs_of_nonneg ((Cf.credit_nonneg a q S.u₀).trans (Cf.credit_cap a q S.u₀))]
          exact mul_le_mul_of_nonneg_left hcr (Nat.cast_nonneg _)
        have hfr_nn : 0 ≤ fr_abs := (abs_nonneg _).trans hfr
        have hD₀p := S.hD₀_pos
        have hsum_w : (∑ j : Fin (r₄Card J_sym n_coord), ∑ τ_e : E →+* ℂ, Cf.weight τ_e q j) ≤
            (r₄Card J_sym n_coord : ℝ) * (Module.finrank ℚ E : ℝ) * S.D₀_res :=
          (Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun _ _ =>
            (discount_bounds _ S.hD₀_pos.le j).2).trans (by positivity)
        have hr4_1 : (1 : ℝ) ≤ (r₄Card J_sym n_coord : ℝ) := by exact_mod_cast NeZero.pos (r₄Card J_sym n_coord)
        have ht1 : (0 : ℝ) ≤ (r₄Card J_sym n_coord : ℝ) * (Module.finrank ℚ E : ℝ) * S.D₀_res := by positivity
        have ht2 : (0 : ℝ) ≤ (r₄Card J_sym n_coord : ℝ) * fr_abs := mul_nonneg (Nat.cast_nonneg _) hfr_nn
        unfold Menu.rateCap
        refine max_le ((neg_le_abs _).trans (by linarith only [hfr, ht1, ht2])) ?_
        have hneg : -Cf.floorRate S.D_sw q ≤ fr_abs := (neg_le_abs _).trans hfr
        nlinarith only [hsum_w, hneg, hfr_nn, hr4_1, ht1, ht2]
    have h1 : |∑ _τ : E →+* ℂ, (Real.log (Real.exp S.W_0) - Real.log (S.k_full i_idx : ℝ))| ≤
        (Module.finrank ℚ E : ℝ) * ((G : ℝ) ^ 41 + (G : ℝ) ^ 40) := by
      simp only [Real.log_exp, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
        abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hk_nn : 0 ≤ Real.log (S.k_full i_idx : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos (S.k_full i_idx))
      have hW_nn : 0 ≤ S.W_0 := (by positivity : (0 : ℝ) ≤ (G : ℝ) ^ 40).trans S.hW₀_lo
      exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg hW_nn).le.trans S.hW₀_hi)
        ((abs_of_nonneg hk_nn).le.trans (S.hprefix_log i_idx hi_idx)))
    have h2 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.univ) fun q _ => hq_le q)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans S.hprice_aux)
  have hcard_pos : (0 : ℝ) < (Fintype.card (Word m_sub) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsc_pos : (0 : ℝ) < (batch G : ℝ) * S.J.mass := mul_pos (Nat.cast_pos.mpr (NeZero.pos _)) S.hJ_pos
  have hfi : (fun a b : Fin G => Classical.propDecidable (a = b)) = instDecidableEqFin G :=
    Subsingleton.elim _ _
  have hcb_bounds : Varying.Bounds D_base (subStep p_sel x_st.step) p_sub f_sub
      S.H_sel ((g : ℝ) ^ 2) S.cap (overhead E + S.Δ₀_shift) 0 S.δ_sub := by
    refine Varying.clip_ready D_base (subStep p_sel x_st.step) p_sub f_sub hsteps hanti hfees
      (measured_mono M_s c_u Φ_u hΦ T_sub W S.hJ_pos b_sub) S.hH_sel_pos (one_le_pow₀ S.hg_ge1)
      hD_lo (by simpa using hD_hi) ?_ ?_
    · intro t_val ht_mem
      unfold discrepancy f_sub Calibration.measured
      dsimp only [p_sub]
      rw [hfi]
      rw [uniform_cost M_s c_u Φ_u hΦ T_sub W hM_unit t_val,
        common_price M_s R_s Cf.N Cf.r S_s (S.k_full i_idx) hM_unit Cf.pos hS_pos
          (fun u hu s hs j => Cf.order a u hu s hs _) t_val]
      have hcost : W.C.cost (plain c_u Φ_u hΦ T_sub t_val) =
          ∑ w : Word m_sub, W.C.cost (coordFullTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ S.top (S.k_full i_idx) +
            coordModTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ t_val 0) :=
        cost_plain_subForm (m := m_sub) (Y := Y_w)
          (fun w => S.coordEnv P a (subLift p_sel θ w))
          (fun w => coordFullTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ S.top (S.k_full i_idx))
          S.J (fun (u : Fin (batch G)) w y => S.coordOut P a (subLift p_sel θ w) y u)
          (fun u w => ((detTapeFleet (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀).typed PUnit.unit).post
            (fun v => v u)) hΦ W t_val
      rw [hcost]
      have hdiff_eq : (∑ w : Word m_sub, W.C.cost (coordFullTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ S.top (S.k_full i_idx) +
            coordModTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ t_val 0)) /
            ((batch G : ℝ) * (Fintype.card (Word m_sub) : ℝ) * S.J.mass) - b_sub -
          t_val * (𝔼 w : Word m_sub, original R_s Cf.r S_s (S.k_full i_idx) w) =
          𝔼 w : Word m_sub,
            ((W.C.cost (coordFullTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ S.top (S.k_full i_idx) +
              coordModTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ t_val 0) -
              coordBase (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀) /
              ((batch G : ℝ) * S.J.mass) -
            S.top * ((Module.finrank ℚ E : ℝ) * Real.log (S.k_full i_idx : ℝ)) -
            t_val * ((Module.finrank ℚ E : ℝ) *
              ((S.W_0 + ∑ r : Fin G, discount (rkCard J_sym n_coord) S.D₀_res (subLift p_sel θ w r)) -
                Real.log (S.k_full i_idx : ℝ)))) := by
        have horig : ∀ w : Word m_sub, original R_s Cf.r S_s (S.k_full i_idx) w =
            (Module.finrank ℚ E : ℝ) *
              ((S.W_0 + ∑ r : Fin G, discount (rkCard J_sym n_coord) S.D₀_res (subLift p_sel θ w r)) -
                Real.log (S.k_full i_idx : ℝ)) := fun w => by
          have hc : original R_s Cf.r S_s (S.k_full i_idx) w =
              original (Cf.ledger a) Cf.r (Cf.scale a) (S.k_full i_idx) (subLift p_sel θ w) := by
            simp only [original, units, subLedger, Calibration.size, subScales, subLift]
            rfl
          rw [hc, Cf.original_eq a (S.k_full i_idx)]
          change (∑ _τ : E →+* ℂ, (Real.log (Real.exp S.W_0) - Real.log (S.k_full i_idx : ℝ))) +
            (∑ q : Fin G, ∑ _τ : E →+* ℂ, discount (rkCard J_sym n_coord) S.D₀_res (subLift p_sel θ w q)) = _
          simp only [Real.log_exp, Finset.sum_const, Finset.card_univ,
            Embeddings.card, nsmul_eq_mul, ← Finset.mul_sum]
          ring
        simp_rw [horig]
        exact mean_plain_subForm
          (fun w : Word m_sub => W.C.cost (coordFullTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ S.top (S.k_full i_idx) +
            coordModTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ t_val 0))
          (fun w => coordBase (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀)
          (fun w => (Module.finrank ℚ E : ℝ) *
              ((S.W_0 + ∑ r : Fin G, discount (rkCard J_sym n_coord) S.D₀_res (subLift p_sel θ w r)) -
                Real.log (S.k_full i_idx : ℝ)))
          (batch G) S.J.mass (S.top * ((Module.finrank ℚ E : ℝ) * Real.log (S.k_full i_idx : ℝ)))
          t_val (Nat.cast_pos.mpr (NeZero.pos _)) S.hJ_pos
      rw [hdiff_eq]
      exact (Finset.abs_expect_le ..).trans (Finset.expect_le Finset.univ_nonempty fun w _ =>
        S.single_coord_uniform P W hi_fill ha hi_idx (subLift p_sel θ w) ht_mem)
    · intro l_d u_d hl_nn hlu hu_le hu_anti
      dsimp only [p_sub]
      rw [hfi]
      rw [← sweep_shiftR M_s R_s Cf.N Cf.r Cf.pos S.Δ₀_shift S_s (S.k_full i_idx) f_sub (overhead E) 0 l_d u_d]
      have hval : ∀ (u : Fin (batch G)) (w : Word m_sub),
          datum (m := m_sub) (Φ_u u) w = fun y => S.coordOut P a (subLift p_sel θ w) (y w) u :=
        fun u w => datum_subForm (m := m_sub) Y_w (fun w y => S.coordOut P a (subLift p_sel θ w) y u) w
      have hsmall : ∀ (u : Fin (batch G)) (τ_e : E →+* ℂ) (w : Word m_sub) (y : Y_w w),
          ‖τ_e (S.coordOut P a (subLift p_sel θ w) y u : E)‖ ≤
            size (shiftR Cf.r S.Δ₀_shift) S_s τ_e w / 2 := by
        intro u τ_e w y
        rw [size_shiftR]
        exact raw.small u τ_e (subLift p_sel θ w) y
      have hps := pack_sweep (m := m_sub) (Y := ∀ w, Y_w w) (A := A_w)
        M_s R_s Cf.N c_u Φ_u hΦ T_sub W sw.Npos hsound hT_pure l_d u_d hl_nn hlu hu_anti
        sw.y sw.lift (sw.cop PUnit.unit) (sw.kpos PUnit.unit) sw.basic sw.small
        (shiftR Cf.r S.Δ₀_shift) S_s (shiftR_pos Cf.r Cf.pos S.Δ₀_shift) hS_pos
        (D := Y_w) (Equiv.refl _) (fun u w y => S.coordOut P a (subLift p_sel θ w) y u)
        (fun u w y => congrFun (hval u w) y)
        hsmall hwide ?_ ?_ (fun _ => rfl) S.hJ_pos (NeZero.pos _) b_sub
      · exact hps
      · intro κ _ L V_w x_w hsees u i_w k_u _ s_sl hs_sl w hpos
        have hsees_w : V_w.Sees ((coordFullTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ S.top (S.k_full i_idx)).read L)
            (fun t_w y => x_w t_w y w) := (sees_testPi (L := L)
              (A := fun w => S.coordEnv P a (subLift p_sel θ w))
              (t := fun w => coordFullTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ S.top (S.k_full i_idx))).mp hsees w
        rw [coordFullTest, Test.read_add, World.sees_sup] at hsees_w
        simp only [hval u w]
        exact coordMarker_emits P S.r_kit hz_eq S.hN le_rfl S.hη_lt S.F_impl S.top S.htop_Hf S.htop_em
          S.hpad_z S.a₀ S.b₀ S.D₀_res S.r_menu S.hr_menu (by change S.v_per.resPrime = S.B.p none; rw [congrFun S.hB_p none]; exact S.hv_per_p)
          a (subLift p_sel θ w) L V_w _ hsees_w.1 u (u_d i_w) ⟨(hl_nn i_w).trans (hlu i_w), hu_le i_w⟩
          k_u s_sl hs_sl hpos
      · intro κ _ L V_w x_w hsees u i_w w
        have hsees_w : V_w.Sees ((coordFullTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ S.top (S.k_full i_idx)).read L)
            (fun t_w y => x_w t_w y w) := (sees_testPi (L := L)
              (A := fun w => S.coordEnv P a (subLift p_sel θ w))
              (t := fun w => coordFullTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ S.top (S.k_full i_idx))).mp hsees w
        rw [coordFullTest, Test.read_add, World.sees_sup] at hsees_w
        simp only [hval u w]
        exact (coordModTest_taps (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ L V_w _ hsees_w.2 u).mono (hu_le i_w)
  have hvar := hcb_bounds.apply S.hH_sel_pos (one_le_pow₀ S.hg_ge1)
    (by simp only [Fintype.card_fin, S.hG_eq]; push_cast; rw [← pow_mul])
    (by rw [Fintype.card_fin]; exact S.hcap_GH) S.hcap_g6
    (add_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) S.hΔ₀_nn)
  convert hvar.trans S.hrem_sub
set_option maxHeartbeats 1800000 in
/-- Convexity secant bound on a sub-slice of size `r₂`, controlling `leftMid - leftPay` and `rightPay`. -/
theorem subslice_secant_bound (P : GridPassEnv S.B) (W : WindowPrice.System E)
    (p_sel : Fin G) (x_st : State E (Fin (G ^ 2)) G (r₄Card J_sym n_coord))
    (hx : Valid S.B_sw S.H_sel p_sel.val x_st)
    {i_fill : ℕ} (hi_fill : i_fill ≤ G) {a : History G (Fin (G ^ 2))} (ha : Filled i_fill a)
    (θ : Fin (r₂Card J_sym n_coord) → Fin (r₄Card J_sym n_coord))
    {i_idx : ℕ} (hi_idx : i_idx < τ + 1 + a_step)
    {z : ℝ} (hz : z ∈ Set.Icc 0 S.H_sel) :
    letI : NeZero (r₂Card J_sym n_coord) := neZero_r₂Card
    letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
    let m_sub := subWidth (r₄Card J_sym n_coord) p_sel (r₂Card J_sym n_coord)
    let Y_w : Word m_sub → Type := fun w => S.coordY P a (subLift p_sel θ w)
    letI : ∀ w : Word m_sub, Fintype (Y_w w) := fun _ => Fintype.ofFinite _
    letI : Fintype (∀ w : Word m_sub, Y_w w) := Fintype.ofFinite _
    let A_w : Env (∀ w, Y_w w) := Env.pi fun w => S.coordEnv P a (subLift p_sel θ w)
    let c_u : Fin (batch G) → Cut := fun _ => Cut.full S.J
    let Φ_u : Fin (batch G) → (Word m_sub → 𝓞 E) →ₗ[𝓞 E] ((∀ w, Y_w w) → 𝓞 E) :=
      fun u => subForm Y_w (fun w y => S.coordOut P a (subLift p_sel θ w) y u)
    let hΦ : ∀ u w, A_w.Typed (c_u u).J (datum (m := m_sub) (Φ_u u) w) :=
      fun u w => by
        rw [show datum (m := m_sub) (Φ_u u) w = fun y => S.coordOut P a (subLift p_sel θ w) (y w) u from
          funext fun y => Trial.single _ w y]
        intro y₁ y₂ hy
        exact (((detTapeFleet (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀).typed PUnit.unit).post
          (fun v => v u)) (hy w)
    let T_sub : Test E A_w :=
      testPi (A := fun w => S.coordEnv P a (subLift p_sel θ w))
        fun w => coordFullTest (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀ S.top (S.k_full i_idx)
    let sc_row : ℝ := (batch G : ℝ) * S.J.mass *
      (Fintype.card (OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀) : ℝ)
    let slope_sub : ℝ := (r₂Card J_sym n_coord : ℝ) * (S.Cf P).offset p_sel (S.k_full i_idx) +
      (Module.finrank ℚ E : ℝ) * ∑ j : Fin (r₂Card J_sym n_coord), discount (rkCard J_sym n_coord) S.D₀_res (θ j)
    let cost_at : ℝ → ℝ := fun u =>
      W.C.cost (pack (subFactors p_sel x_st) c_u Φ_u hΦ T_sub
        (Varying.depth (S.D₁ + u) (subStep p_sel x_st.step))) / sc_row
    |cost_at z - cost_at 0 - z * slope_sub| ≤ S.ξ_sel / 2 := by
  letI : NeZero (r₂Card J_sym n_coord) := neZero_r₂Card
  letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
  letI : NeZero (batch G) := S.hn_kit
  intro m_sub Y_w A_w c_u Φ_u hΦ T_sub sc_row slope_sub cost_at
  letI : ∀ w : Word m_sub, Fintype (Y_w w) := fun _ => Fintype.ofFinite _
  letI : ∀ w : Word m_sub, Nonempty (Y_w w) := fun w =>
    (detTapeFleet (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀).work.ne
  letI : Fintype (∀ w : Word m_sub, Y_w w) := Fintype.ofFinite _
  let b_sub : ℝ :=
    (∑ w : Word m_sub, coordBase (S.tape P a (subLift p_sel θ w)) S.F_impl S.hs₀) /
      ((batch G : ℝ) * (Fintype.card (Word m_sub) : ℝ) * S.J.mass) +
    S.top * ((Module.finrank ℚ E : ℝ) * Real.log (S.k_full i_idx : ℝ))
  let p_sub := expected (subFactors p_sel x_st) (subLedger p_sel θ (S.Cf P) a)
    (S.Cf P).N (S.Cf P).r (subScales p_sel θ (S.Cf P) a) (S.k_full i_idx)
  let f_sub := measured (subFactors p_sel x_st) c_u Φ_u hΦ T_sub W S.J.mass b_sub
  have hr2_pos : (0 : ℝ) < (r₂Card J_sym n_coord : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hcard_eq : (Fintype.card (Word m_sub) : ℝ) =
      (Fintype.card (OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel S.u₀) : ℝ) *
        (r₂Card J_sym n_coord : ℝ) := by
    rw [← Fintype.card_congr (subLanes p_sel S.u₀), Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hsc_pos : 0 < sc_row := by
    dsimp [sc_row]; exact mul_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos _)) S.hJ_pos)
      (Nat.cast_pos.mpr Fintype.card_pos)
  have hmean : (r₂Card J_sym n_coord : ℝ) * (𝔼 w : Word m_sub, p_sub w) = slope_sub := by
    rw [expected_mean (subFactors p_sel x_st) (subLedger p_sel θ (S.Cf P) a) (S.Cf P).N (S.Cf P).r
      (subScales p_sel θ (S.Cf P) a) (S.k_full i_idx) (subFactors_unit p_sel hx) (S.Cf P).pos
      (fun τ_e q j => (S.Cf P).scale_pos a τ_e q _) (fun u hu s hs j => (S.Cf P).order a u hu s hs _),
      subOriginal_mean p_sel S.u₀ θ (S.Cf P) S.D₀_res (fun _ _ _ => rfl) a (S.k_full i_idx),
      Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
    dsimp [slope_sub]; field_simp [hr2_pos.ne']
  have hphi_eq : ∀ u : ℝ, cost_at u - cost_at 0 - u * slope_sub =
      (r₂Card J_sym n_coord : ℝ) * (discrepancy p_sub f_sub (Varying.depth (S.D₁ + u) (subStep p_sel x_st.step)) -
        discrepancy p_sub f_sub (Varying.depth S.D₁ (subStep p_sel x_st.step))) := by
    intro u
    unfold discrepancy f_sub Calibration.measured Calibration.price
    have hp_diff : (𝔼 w : Word m_sub, Varying.depth (S.D₁ + u) (subStep p_sel x_st.step) w * p_sub w) -
        (𝔼 w : Word m_sub, Varying.depth S.D₁ (subStep p_sel x_st.step) w * p_sub w) =
        u * (𝔼 w : Word m_sub, p_sub w) := by
      rw [← Finset.expect_sub_distrib, Finset.mul_expect]
      refine Finset.expect_congr rfl fun w _ => ?_; unfold Varying.depth; ring
    have hden : (batch G : ℝ) * (Fintype.card (Word m_sub) : ℝ) * S.J.mass =
        (r₂Card J_sym n_coord : ℝ) * sc_row := by dsimp only [sc_row]; rw [hcard_eq]; ring
    rw [hden, ← hmean]
    dsimp only [cost_at]
    have hcr1 : (r₂Card J_sym n_coord : ℝ) *
        (W.C.cost (pack (subFactors p_sel x_st) c_u Φ_u hΦ T_sub
          (Varying.depth (S.D₁ + u) (subStep p_sel x_st.step))) / ((r₂Card J_sym n_coord : ℝ) * sc_row)) =
        W.C.cost (pack (subFactors p_sel x_st) c_u Φ_u hΦ T_sub
          (Varying.depth (S.D₁ + u) (subStep p_sel x_st.step))) / sc_row := by
      field_simp [hr2_pos.ne', hsc_pos.ne']
    have hcr0 : (r₂Card J_sym n_coord : ℝ) *
        (W.C.cost (pack (subFactors p_sel x_st) c_u Φ_u hΦ T_sub
          (Varying.depth S.D₁ (subStep p_sel x_st.step))) / ((r₂Card J_sym n_coord : ℝ) * sc_row)) =
        W.C.cost (pack (subFactors p_sel x_st) c_u Φ_u hΦ T_sub
          (Varying.depth S.D₁ (subStep p_sel x_st.step))) / sc_row := by
      field_simp [hr2_pos.ne', hsc_pos.ne']
    have hz0 : S.D₁ + 0 = S.D₁ := add_zero _
    have hp2 : (r₂Card J_sym n_coord : ℝ) *
          (𝔼 w : Word m_sub, Varying.depth (S.D₁ + u) (subStep p_sel x_st.step) w * p_sub w) -
        (r₂Card J_sym n_coord : ℝ) *
          (𝔼 w : Word m_sub, Varying.depth S.D₁ (subStep p_sel x_st.step) w * p_sub w) =
        (r₂Card J_sym n_coord : ℝ) * u * (𝔼 w : Word m_sub, p_sub w) := by
      rw [← mul_sub, hp_diff]; ring
    rw [hz0]; linarith only [hcr1, hcr0, hp2]
  let A_half : ℝ := S.D₁ / 2
  have hA_pos : 0 < A_half := by dsimp [A_half, D₁]; have := S.hG4; positivity
  let R_rem : ℝ := (4 * S.H_sel + 6) * (g : ℝ) ^ 7
  have hR_nn : 0 ≤ R_rem := by dsimp [R_rem]; have := S.hH_sel_pos; positivity
  have hv0 := S.subslice_variation P W p_sel x_st hx hi_fill ha (by unfold r₄Card; omega) θ hi_idx
    (D_base := S.D₁)
    (by dsimp only [A_half, JointSetup.D₁, JointSetup.H_sel] at hA_pos ⊢; linarith only [S.hD_lvl_half, hA_pos])
    (by dsimp only [A_half, JointSetup.D₁, JointSetup.H_sel, JointSetup.top] at hA_pos ⊢; linarith only [S.ht_top_mid, hA_pos])
  have hvpos := S.subslice_variation P W p_sel x_st hx hi_fill ha (by unfold r₄Card; omega) θ hi_idx
    (D_base := S.D₁ + A_half)
    (by dsimp only [A_half, JointSetup.D₁, JointSetup.H_sel] at hA_pos ⊢; linarith only [S.hD_lvl_half, hA_pos])
    S.ht_top_mid
  have hvneg := S.subslice_variation P W p_sel x_st hx hi_fill ha (by unfold r₄Card; omega) θ hi_idx
    (D_base := S.D₁ + (-A_half))
    (by dsimp only [A_half, JointSetup.D₁, JointSetup.H_sel]; linarith only [S.hD_lvl_half])
    (by dsimp only [A_half, JointSetup.D₁, JointSetup.H_sel, JointSetup.top] at hA_pos ⊢; linarith only [S.ht_top_mid, hA_pos])
  let φ : ℝ → ℝ := fun u => cost_at u - cost_at 0 - u * slope_sub
  have hconv : ConvexOn ℝ (Set.Icc (-A_half) A_half) φ := by
    refine ⟨convex_Icc _ _, fun x _ y _ s₁ s₂ hs₁ hs₂ hs12 => ?_⟩
    have hdep : ∀ u : ℝ, Varying.depth (S.D₁ + u) (subStep (n_sub := r₂Card J_sym n_coord) p_sel x_st.step) =
        fun w => u + Varying.depth S.D₁ (subStep (n_sub := r₂Card J_sym n_coord) p_sel x_st.step) w :=
        fun u => funext fun w => by
      unfold Varying.depth; ring
    have hmix : Test.Mix s₁ s₂
        (pack (subFactors p_sel x_st) c_u Φ_u hΦ T_sub (Varying.depth (S.D₁ + x) (subStep p_sel x_st.step)))
        (pack (subFactors p_sel x_st) c_u Φ_u hΦ T_sub (Varying.depth (S.D₁ + y) (subStep p_sel x_st.step)))
        (pack (subFactors p_sel x_st) c_u Φ_u hΦ T_sub (Varying.depth (S.D₁ + (s₁ * x + s₂ * y)) (subStep p_sel x_st.step))) := by
      rw [hdep x, hdep y, hdep (s₁ * x + s₂ * y)]
      exact pack_mix (subFactors p_sel x_st) c_u Φ_u hΦ T_sub hs12 _ x y
    have hcm := div_le_div_of_nonneg_right (W.C_mix hs₁ hs₂ hmix) hsc_pos.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at hcm
    simp only [smul_eq_mul, φ, cost_at] at hcm ⊢
    have hc0 : W.C.cost (pack (subFactors p_sel x_st) c_u Φ_u hΦ T_sub
          (Varying.depth (S.D₁ + 0) (subStep p_sel x_st.step))) / sc_row =
        s₁ * (W.C.cost (pack (subFactors p_sel x_st) c_u Φ_u hΦ T_sub
          (Varying.depth (S.D₁ + 0) (subStep p_sel x_st.step))) / sc_row) +
        s₂ * (W.C.cost (pack (subFactors p_sel x_st) c_u Φ_u hΦ T_sub
          (Varying.depth (S.D₁ + 0) (subStep p_sel x_st.step))) / sc_row) := by
      linear_combination -hs12 * (W.C.cost (pack (subFactors p_sel x_st) c_u Φ_u hΦ T_sub
          (Varying.depth (S.D₁ + 0) (subStep p_sel x_st.step))) / sc_row)
    linarith only [hcm, hc0]
  have hcb := convex_secant_bound hA_pos (by positivity : 0 ≤ 2 * (r₂Card J_sym n_coord : ℝ) * R_rem)
    hconv (by simp [φ])
    (by dsimp [φ]; rw [hphi_eq A_half, abs_mul, Nat.abs_cast]
        exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hvpos hv0)) hr2_pos.le).trans_eq (by ring))
    (by dsimp [φ]; rw [hphi_eq (-A_half), abs_mul, Nat.abs_cast]
        exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hvneg hv0)) hr2_pos.le).trans_eq (by ring))
    ⟨hz.1, hz.2.trans S.hH_sel_bound⟩
  refine hcb.trans ?_
  have hz_le := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz.2 hA_pos.le)
    (by positivity : 0 ≤ 2 * (r₂Card J_sym n_coord : ℝ) * R_rem)
  exact hz_le.trans S.hsecant_sub
end SubSliceSelection
end JointSetup
end
end Erdos137.FinalPlan
