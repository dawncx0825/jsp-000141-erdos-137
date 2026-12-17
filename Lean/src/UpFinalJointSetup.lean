import UpFinalDirectQuote
import UpFinalDirectFall
import UpFinalDirectScale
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
set_option maxHeartbeats 24000000 in
theorem joint_polar_setup {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
    [DecidableEq J_sym] [IsGalois ℚ E] {X Z M n_coord : ℕ} [NeZero M]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    (A : Arrangement hζ V U fee D_leaf)
    (e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym))
    [NeZero (rkCard J_sym n_coord)]
    (hX : 2 ≤ X) (ht1 : 1 < t) (z_pow : ℕ) (hz_eq : Z + 1 = 2 ^ z_pow)
    (T : Finset (FinPlace E)) {C₀ H_req : ℝ} (D₀_req : ℝ) {ε_clean : ℝ}
    (hC₀ : 0 < C₀) (hH_req : 0 ≤ H_req) (hε_clean : 0 < ε_clean)
    (b_start l_step a_step : ℕ)
    (τ_fn : ℕ → ℕ) (hτ : ∀ᶠ G : ℕ in atTop, (τ_fn G : ℝ) ≤ (G : ℝ) ^ 38) :
    ∃ T_kit : Finset (FinPlace E),
      T ⊆ T_kit ∧ Carry.Closed T_kit ∧ Carry.support T ∣ Carry.support T_kit ∧
      2 ≤ Carry.support T_kit ∧
      ∀ᶠ g : ℕ in atTop,
        let G := g ^ 8
        ∃ p₀ : Nat.Primes, ∀ p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes,
          (∀ j, p j ≠ p₀ ∧ Eligible E C₀ (p j) ∧
            periodTarget G j < Real.log (p j).val ∧
            Real.log (p j).val < periodTarget G j + 1 ∧
            Carry.support T < (p j).val) →
          Nonempty (JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean
            b_start l_step a_step G g (τ_fn G) p) := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  letI : Nonempty (Cell X) := ⟨(⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩, false)⟩
  letI : NeZero (r₂Card J_sym n_coord) := neZero_r₂Card
  letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
  obtain ⟨T_kit, hT_sub, hT_cl, hT_dvd, hT_sup2⟩ := closed_superset_nonempty T
  refine ⟨T_kit, hT_sub, hT_cl, hT_dvd, hT_sup2, ?_⟩
  obtain ⟨C_alloc, D_alloc, hC_alloc, hD_alloc, halloc⟩ := allocate_yg A
  obtain ⟨L_fil, hL_fil_nn, hfil_log⟩ := fillerCount_eventually_le_log A D_alloc
  obtain ⟨C_v, hC_v_pos, hkit_ev⟩ :=
    explicit_pool_kit_eventually E T_kit hT_cl (Bool × Cell X) Z
  let rk := rkCard J_sym n_coord
  let r₂ := r₂Card J_sym n_coord
  let r₄ := r₄Card J_sym n_coord
  let d_E : ℝ := (Module.finrank ℚ E : ℝ)
  have hd_E_pos : 0 < d_E := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := E))
  have hrk_pos : (0 : ℝ) < (rk : ℝ) := by exact_mod_cast NeZero.pos rk
  have hr₂_pos : (0 : ℝ) < (r₂ : ℝ) := by exact_mod_cast NeZero.pos r₂
  have hr₄_pos : (0 : ℝ) < (r₄ : ℝ) := by exact_mod_cast NeZero.pos r₄
  let denom : ℕ := Pool.denom (Bool × Cell X) Z
  have hden_pos : 0 < denom := denom_pos (J₀ := Bool × Cell X) Z
  have hden_r : (0 : ℝ) < (denom : ℝ) := by exact_mod_cast hden_pos
  let K_D : ℕ := max 1 (Nat.ceil (max 0 D₀_req))
  have hKD_pos : 0 < K_D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let H_s : ℝ := max 1 H_req
  have hHs_pos : 0 < H_s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ξ : ℝ := ε_clean / (2 * ((r₂ : ℝ) + 2) * 6)
  have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
  let η : ℝ := ξ / (4 * (r₄ : ℝ))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let δ_r : ℝ := ξ / (4 * (r₂ : ℝ) * H_s * d_E)
  have hδ_r_pos : 0 < δ_r := by dsimp [δ_r]; positivity
  let N_parts : ℝ := (Fintype.card (Parts X Z) : ℝ)
  let N_gal : ℝ := (Fintype.card Gal(E/ℚ) : ℝ)
  let N_mesh : ℝ := (Fintype.card A.m.s : ℝ)
  let N_menu : ℕ := max (Fintype.card (Parts X Z)) 1
  let N_bas : ℝ := (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ)
  let b_std := RingOfIntegers.basis E
  let C_b : ℝ := (exists_basis_arch_const b_std).choose
  let C_b1 : ℝ := max 1 C_b
  let B_arch : ℝ := basisSumSup E
  let d_dep : ℕ := partsDepthBound X Z
  let M_mult : ℕ := 1 + ∑ t_i : ↥T_kit, Carry.multiplicity T_kit t_i.val
  let K_sup : ℝ := Real.log (Carry.support T_kit : ℝ)
  have hK_sup_nn : 0 ≤ K_sup := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Carry.support T_kit))
  let K_field : ℝ := ∑ t_i : ↥T_kit, Real.log (Nat.card (Local.FieldAt t_i.val))
  let K_port : ℝ := ∑ y : Parts X Z, |Real.log (portion y)|
  let K_base : ℝ := ∑ j : J_sym, |(Erdos137.Price.packet hζ 1 t (V j)).B / d_E|
  let k₁ : ℕ := Fintype.card J_sym + 1
  -- Main G-level asymptotic bundle
  have hG_basic : ∀ᶠ G : ℕ in atTop,
      4 ≤ G ∧ 10 ≤ Real.log (G : ℝ) ∧
      Real.log (G : ℝ) ^ 2 ≤ (G : ℝ) / 2 ∧
      eps G ≤ (G : ℝ) / 4 ∧
      (eps G) ^ 2 ≤ eps G / 10 ∧
      Real.log t ≤ (Real.log (G : ℝ)) ^ 8 ∧
      K_sup ≤ 4 * (Real.log (G : ℝ)) ^ 2 ∧
      K_sup ≤ (Real.log (G : ℝ)) ^ 8 ∧
      C_v * Real.log (G : ℝ) ≤ 4 * (Real.log (G : ℝ)) ^ 2 ∧
      C_v * Real.log (G : ℝ) ≤ (Real.log (G : ℝ)) ^ 8 ∧
      K_port ≤ (G : ℝ) / 4 ∧
      K_base ≤ (2 * (G : ℝ)) ^ 2 := by
    have heps0 : Tendsto (fun G : ℕ => eps G) atTop (𝓝 0) := by
      simpa using Calendar.decay 0
    filter_upwards [
      eventually_ge_atTop (4 : ℕ),
      go.eventually (eventually_ge_atTop (10 : ℝ)),
      eventually_log_pow_le_rpow 2 (c := 2) (α := 1) zero_lt_one,
      heps0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      eventually_log_pow_le_rpow 0 (c := max 0 (Real.log t)) (α := 1) zero_lt_one,
      eventually_const_mul_log_pow_le_log_pow 0 (max 0 K_sup),
      eventually_const_mul_log_pow_le_log_pow 1 C_v,
      eventually_const_le_pow (4 * K_port) zero_lt_one,
      eventually_const_le_pow (K_base + Real.log t) zero_lt_one,
      go.eventually (eventually_ge_atTop (max (Real.log t) (max K_sup C_v)))
    ] with G hG4 hlog10 hlog2 heps _ _ _ hkp hkb hbig
    have hlog1 : 1 ≤ Real.log (G : ℝ) := by linarith only [hlog10]
    have hG_r : (4 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG4
    have hlog_le_p2 : Real.log (G : ℝ) ≤ (Real.log (G : ℝ)) ^ 2 := by nlinarith only [hlog1]
    have hlog2_le_p8 : (Real.log (G : ℝ)) ^ 2 ≤ (Real.log (G : ℝ)) ^ 8 :=
      pow_le_pow_right₀ hlog1 (by decide)
    have heps_nn : 0 ≤ eps G := (eps_pos G).le
    have hlt_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    refine ⟨hG4, hlog10, ?_, heps.trans (by linarith only [hG_r]), by nlinarith only [heps, heps_nn], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Real.rpow_one] at hlog2; linarith only [hlog2]
    · have ht_l : Real.log t ≤ Real.log (G : ℝ) := (le_max_left _ _).trans hbig
      linarith only [ht_l, hlog_le_p2, hlog2_le_p8]
    · have hk_l : K_sup ≤ Real.log (G : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
      nlinarith only [hk_l, hlog1, hlog_le_p2]
    · have hk_l : K_sup ≤ Real.log (G : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
      linarith only [hk_l, hlog_le_p2, hlog2_le_p8]
    · have hc_l : C_v ≤ Real.log (G : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hbig
      nlinarith only [hc_l, hlog1, hC_v_pos]
    · have hc_l : C_v ≤ Real.log (G : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hbig
      have h1 : C_v * Real.log (G : ℝ) ≤ (Real.log (G : ℝ)) ^ 2 := by nlinarith only [hc_l, hlog1]
      linarith only [h1, hlog2_le_p8]
    · simp only [pow_one] at hkp; linarith only [hkp]
    · simp only [pow_one] at hkb; nlinarith only [hkb, hlt_nn, hG_r]
  have hG_grid : ∀ᶠ G : ℕ in atTop,
      ((k₁ : ℝ) * (Real.log (G : ℝ)) ^ 8 + 1 + meshMaxVol A) ≤ (G : ℝ) / 4 ∧
      300 * Real.log (G : ℝ) + ((k₁ : ℝ) * (Real.log (G : ℝ)) ^ 8 + 1 + meshMaxVol A) + 1 ≤ (G : ℝ) / 2 ∧
      L_fil * (Real.log (G : ℝ)) ^ 4 ≤ (G : ℝ) ∧
      (K_D : ℝ) * ((denom : ℝ) * (C_v * Real.log (G : ℝ))) ≤ (G : ℝ) ∧
      (b_start : ℝ) + ((τ_fn G : ℝ) + 1 + (a_step : ℝ)) * (l_step : ℝ) + 1 ≤ (G : ℝ) ^ 39 ∧
      (3 + (K_D : ℝ)) * ((denom : ℝ) * (C_v * Real.log (G : ℝ))) + (denom : ℝ) * K_sup ≤ (G : ℝ) ∧
      (G : ℝ) ^ 39 * Real.log (Carry.support T : ℝ) ≤ (G : ℝ) ^ 40 ∧
      (3 : ℝ) ^ d_dep * (G : ℝ) ^ 250 ≤ (G : ℝ) ^ 300 ∧
      1 ≤ (batch G : ℝ) ∧ (G : ℝ) ^ 600 ≤ (batch G : ℝ) ∧
      Real.log ((batch G : ℝ) + 1) ≤ 2 * (Real.log (G : ℝ)) ^ 2 := by
    filter_upwards [
      eventually_log_pow_le_rpow 8 (c := 4 * ((k₁ : ℝ) + 302 + meshMaxVol A)) (α := 1) zero_lt_one,
      eventually_log_pow_le_rpow 4 (c := L_fil) (α := 1) zero_lt_one,
      eventually_log_pow_le_rpow 1 (c := (3 + (K_D : ℝ)) * (denom : ℝ) * C_v + (denom : ℝ) * K_sup + 1) (α := 1) zero_lt_one,
      hτ,
      eventually_const_le_pow ((b_start : ℝ) + (2 + (a_step : ℝ)) * (l_step : ℝ) + 2) zero_lt_one,
      eventually_const_le_pow (max 0 (Real.log (Carry.support T : ℝ))) zero_lt_one,
      eventually_const_le_pow ((3 : ℝ) ^ d_dep) zero_lt_one,
      eventually_batch_ge_pow 600,
      eventually_log_batch_add_one_le,
      eventually_ge_atTop (4 : ℕ),
      go.eventually (eventually_ge_atTop (1 : ℝ))
    ] with G h1 h2 h3 hτG h4 h5 h6 hb600 hlb hG4 hlog1
    simp only [Real.rpow_one, pow_one] at h1 h2 h3 h4 h5 h6
    have hGr : (4 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG4
    have hlog_le8 : Real.log (G : ℝ) ≤ (Real.log (G : ℝ)) ^ 8 :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ hlog1 (by decide))
    have h1_le8 : 1 ≤ (Real.log (G : ℝ)) ^ 8 := one_le_pow₀ hlog1
    have hG1_38 : (1 : ℝ) ≤ (G : ℝ) ^ 38 := one_le_pow₀ (by linarith only [hGr])
    refine ⟨?_, ?_, h2, ?_, ?_, ?_, ?_, ?_, ?_, hb600, hlb⟩
    · linarith only [h1, h1_le8, hlog_le8, mul_le_mul_of_nonneg_left h1_le8 (meshMaxVol_nonneg A)]
    · linarith only [h1, h1_le8, hlog_le8, mul_le_mul_of_nonneg_left h1_le8 (meshMaxVol_nonneg A)]
    · have : (K_D : ℝ) * ((denom : ℝ) * (C_v * Real.log (G : ℝ))) ≤
          ((3 + (K_D : ℝ)) * (denom : ℝ) * C_v + (denom : ℝ) * K_sup + 1) * Real.log (G : ℝ) := by
        linarith only [hlog1, mul_nonneg (mul_nonneg hden_r.le hC_v_pos.le) (zero_le_one.trans hlog1),
          mul_nonneg (mul_nonneg hden_r.le hK_sup_nn) (zero_le_one.trans hlog1)]
      exact this.trans h3
    · have hl_nn : (0 : ℝ) ≤ (l_step : ℝ) := Nat.cast_nonneg _
      calc (b_start : ℝ) + ((τ_fn G : ℝ) + 1 + (a_step : ℝ)) * (l_step : ℝ) + 1
          ≤ (b_start : ℝ) + ((G : ℝ) ^ 38 + 1 + (a_step : ℝ)) * (l_step : ℝ) + 1 := by gcongr
        _ ≤ ((b_start : ℝ) + (2 + (a_step : ℝ)) * (l_step : ℝ) + 2) * (G : ℝ) ^ 38 := by
            have hbs : (0 : ℝ) ≤ (b_start : ℝ) := Nat.cast_nonneg _
            have has : (0 : ℝ) ≤ (a_step : ℝ) := Nat.cast_nonneg _
            have hg1 : (0 : ℝ) ≤ (G : ℝ) ^ 38 - 1 := sub_nonneg.mpr hG1_38
            have p1 := mul_nonneg hbs hg1
            have p2 := mul_nonneg hl_nn hg1
            have p3 := mul_nonneg (mul_nonneg has hl_nn) hg1
            linarith only [p1, p2, p3, hG1_38]
        _ ≤ (G : ℝ) * (G : ℝ) ^ 38 := by gcongr
        _ = (G : ℝ) ^ 39 := by ring
    · linarith only [h3, hlog1, mul_le_mul_of_nonneg_left hlog1 (mul_nonneg hden_r.le hK_sup_nn)]
    · calc (G : ℝ) ^ 39 * Real.log (Carry.support T : ℝ)
          ≤ (G : ℝ) ^ 39 * max 0 (Real.log (Carry.support T : ℝ)) := by gcongr; exact le_max_right _ _
        _ ≤ (G : ℝ) ^ 39 * (G : ℝ) := by gcongr
        _ = (G : ℝ) ^ 40 := by ring
    · calc (3 : ℝ) ^ d_dep * (G : ℝ) ^ 250 ≤ (G : ℝ) * (G : ℝ) ^ 250 := by gcongr
        _ ≤ (G : ℝ) ^ 300 := by
            rw [← pow_succ']
            exact pow_le_pow_right₀ (by linarith only [hGr]) (by decide)
    · exact (one_le_pow₀ (by linarith only [hGr] : (1 : ℝ) ≤ (G : ℝ))).trans hb600
  -- Cleanly state pad + eta bounds without dependent term
  have hG_pad : ∀ᶠ G : ℕ in atTop,
      (d_dep : ℝ) * etaCirc G * ((G : ℝ) ^ 300 * (batch G : ℝ)) ≤ 1 ∧
      2 * (d_dep : ℝ) * etaCirc G ≤ eps G ∧
      etaCirc G ≤ 1 / 2 := by
    have hratio : Tendsto (fun G : ℕ => 2 * (d_dep : ℝ) * Real.exp (-(Real.log (G : ℝ)) ^ 4 + (Real.log (G : ℝ)) ^ 2))
        atTop (𝓝 0) := by
      have hsub : ∀ᶠ G : ℕ in atTop, -(Real.log (G : ℝ)) ^ 4 + (Real.log (G : ℝ)) ^ 2 ≤ -((2 : ℝ)⁻¹ * (Real.log (G : ℝ)) ^ 4) := by
        filter_upwards [go.eventually (eventually_ge_atTop (2 : ℝ))] with G hl
        have hsq : 4 ≤ (Real.log (G : ℝ)) ^ 2 := by nlinarith only [hl]
        have hp4 : (Real.log (G : ℝ)) ^ 4 = ((Real.log (G : ℝ)) ^ 2) ^ 2 := by ring
        nlinarith only [hsq, hp4]
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
        ((tendsto_rpow_mul_exp_neg_log4 0 (1 / 2) (by norm_num)).const_mul (2 * (d_dep : ℝ)) |>
          fun h => by simpa [mul_zero] using h)
      filter_upwards [hsub] with G hG
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hG) (by positivity)
    filter_upwards [
      eventually_rpow_batch_exp_neg_log4_le 1 (d_dep : ℝ) 300 1 zero_lt_one 0,
      hratio.eventually (eventually_le_nhds zero_lt_one),
      (tendsto_rpow_mul_exp_neg_log4 0 1 zero_lt_one).eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    ] with G h1 h2 h3
    simp only [Nat.cast_zero, neg_zero, zpow_zero, pow_one, neg_one_mul] at h1 h3
    rw [show (300 : ℝ) = ((300 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    refine ⟨by simpa [etaCirc, mul_assoc, mul_left_comm, mul_comm] using h1, ?_, by simpa [etaCirc] using h3⟩
    have hexp_pos : 0 < eps G := eps_pos G
    have hmul : 2 * (d_dep : ℝ) * Real.exp (-(Real.log (G : ℝ)) ^ 4 + (Real.log (G : ℝ)) ^ 2) * eps G ≤ eps G :=
      (mul_le_mul_of_nonneg_right h2 hexp_pos.le).trans_eq (one_mul _)
    convert hmul using 1
    unfold etaCirc eps
    rw [mul_assoc (2 * (d_dep : ℝ)), ← Real.exp_add]
    ring_nf
  -- Build poly-level bounds for `hδ_open_le`, `hρ_allow`, `hϵ_quote`, `hsmall_exp`, `hD_sw_room`, `hprice_aux`
  let K_arch : ℝ :=
    max 1 (Real.log (2 * max 1 B_arch) + N_parts * (Real.log (coordArchConst E) +
      Real.log (max 1 B_arch) + 1) + N_parts * (4 * Shadow.multCost b_std +
      3 * Real.log (max 1 (C_b1 * max 1 (B_arch * (Carry.support T_kit : ℝ) ^ 2))) + 100))
  let K_step : ℝ :=
    (3 : ℝ) ^ (Fintype.card (Parts X Z)) * N_parts * N_bas * (4 * (N_parts + 1) + 100) +
    ((Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) * Fintype.card A.m.s + 3) * 3 : ℝ) *
      (2 + |Output.archLoss b_std| + d_E + 10)
  have hG_decay : ∀ᶠ G : ℕ in atTop,
      (M_mult * denom : ℝ) * 4 ≤ (G : ℝ) ∧
      (Fintype.card (Pool.Places T_kit) : ℝ) * (N_parts * (3 : ℝ) ^ d_dep *
        (d_E * C_v + |K_field| + 1)) * 100 ≤ (G : ℝ) ^ 10 ∧
      (4 * (G : ℝ) ^ 310 + 3 * d_E * (G : ℝ) ^ 42) ≤ (G : ℝ) ^ 320 ∧
      K_step * ((G : ℝ) ^ 400 * (batch G : ℝ) ^ 2 * Real.exp (-(1 : ℝ) * (Real.log (G : ℝ)) ^ 4)) ≤ (G : ℝ) ^ (-15 : ℤ) ∧
      (N_parts * (3 : ℝ) ^ (Fintype.card (Parts X Z)) * N_bas * 10 * (G : ℝ) ^ 380 *
        (batch G : ℝ) ^ 2 * Real.exp (-(1 : ℝ) * (Real.log (G : ℝ)) ^ 4)) ≤ (G : ℝ) ^ (-20 : ℤ) ∧
      ((G : ℝ) ^ 400 * (batch G : ℝ) ^ 2 * Real.exp (-(1 : ℝ) * (Real.log (G : ℝ)) ^ 4)) ≤ (G : ℝ) ^ (-15 : ℤ) ∧
      (K_step + 10) * (eps G * (G : ℝ) ^ 320) ≤ (G : ℝ) ^ (-15 : ℤ) ∧
      (K_arch + N_parts * (10 + C_v + (L_fil + 2) * ((k₁ : ℝ) + 2 + meshMaxVol A + max 0 C_alloc))) *
        (Real.log (G : ℝ)) ^ 12 ≤ (Real.log (G : ℝ)) ^ 13 / d_E ∧
      Real.log (max 1 (ModO.repConstant b_std)) + ((N_menu + 1 : ℕ) : ℝ) * ((G : ℝ) ^ 6 + 1) +
        (G : ℝ) * (d_E * (Real.log (Nat.factorial r₄ : ℝ) + (r₄ : ℝ) * (3 * (2 * (G : ℝ)) ^ 3)) +
          Real.log (r₄ : ℝ) + 1) ≤ (G : ℝ) ^ 40 ∧
      d_E * ((G : ℝ) ^ 41 + (G : ℝ) ^ 40) +
        (G : ℝ) * (2 * ((r₄ : ℝ) + 1) * (d_E * ((G : ℝ) +
          d_E * (Real.log (Nat.factorial r₄ : ℝ) + (r₄ : ℝ) * (3 * (2 * (G : ℝ)) ^ 3)) +
          Real.log (r₄ : ℝ) + 1) + (r₄ : ℝ) * ((N_menu : ℝ) *
          ((G : ℝ) ^ 2 * N_gal * meshMaxVol A + N_parts * N_gal * (G : ℝ)))) +
          (r₄ : ℝ) * d_E * (G : ℝ)) ≤ (G : ℝ) ^ 42 ∧
      (4 * C_b1 * max 1 B_arch * (Carry.support T_kit : ℝ) ^ 2 + Real.log (max 1 C_b1) +
        max 0 C_alloc + Shadow.multCost b_std + |Output.archLoss b_std| +
        ((Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) * Fintype.card A.m.s + 3) * 3 : ℝ) +
        d_E + N_parts + N_bas + C_v + 100) ≤ (G : ℝ) := by
    have hK_step_nn : 0 ≤ K_step := by dsimp [K_step]; positivity
    let C_arch_big : ℝ := d_E * (K_arch + N_parts * (10 + C_v + (L_fil + 2) *
      ((k₁ : ℝ) + 2 + meshMaxVol A + max 0 C_alloc)))
    let C_room : ℝ := Real.log (max 1 (ModO.repConstant b_std)) + 2 * ((N_menu + 1 : ℕ) : ℝ) +
      d_E * (Real.log (Nat.factorial r₄ : ℝ) + 24 * (r₄ : ℝ)) + Real.log (r₄ : ℝ) + 2
    let C_pr : ℝ := 2 * d_E + 2 * ((r₄ : ℝ) + 1) * (d_E * (2 + C_room) +
      (r₄ : ℝ) * ((N_menu : ℝ) * (N_gal * meshMaxVol A + N_parts * N_gal + 1))) + (r₄ : ℝ) * d_E
    let C_misc : ℝ := 4 * C_b1 * max 1 B_arch * (Carry.support T_kit : ℝ) ^ 2 +
      Real.log (max 1 C_b1) + max 0 C_alloc + Shadow.multCost b_std + |Output.archLoss b_std| +
      ((Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) * Fintype.card A.m.s + 3) * 3 : ℝ) +
      d_E + N_parts + N_bas + C_v + 100
    filter_upwards [
      eventually_const_le_pow ((M_mult * denom : ℝ) * 4 + C_misc) zero_lt_one,
      eventually_const_le_pow ((Fintype.card (Pool.Places T_kit) : ℝ) * (N_parts * (3 : ℝ) ^ d_dep *
        (d_E * C_v + |K_field| + 1)) * 100 + 3 * d_E + 10) zero_lt_one,
      eventually_rpow_batch_exp_neg_log4_le 2 (K_step + N_parts * (3 : ℝ) ^ (Fintype.card (Parts X Z)) * N_bas * 10 + 1)
        400 1 zero_lt_one 20,
      eventually_eps_mul_pow_le (K_step + 10) 320 15,
      eventually_const_mul_log_pow_le_log_pow 12 C_arch_big,
      eventually_const_le_pow (max 0 C_room + max 0 C_pr) zero_lt_one,
      eventually_ge_atTop (4 : ℕ)
    ] with G h1 h2 h3 h4 h5 h6 hG4
    simp only [pow_one] at h1 h2 h6
    rw [show (400 : ℝ) = ((400 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3
    have hGr : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast (by omega : 1 ≤ G)
    have hG4r : (4 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG4
    have hmisc_nn : 0 ≤ C_misc := by
      dsimp [C_misc]
      have : 0 ≤ Real.log (max 1 C_b1) := Real.log_nonneg (le_max_left _ _)
      have : 0 ≤ Shadow.multCost b_std := multCost_nonneg' b_std
      positivity
    have hMd_nn : (0 : ℝ) ≤ (M_mult * denom : ℝ) * 4 := by positivity
    have hK_nn : 0 ≤ (Fintype.card (Pool.Places T_kit) : ℝ) * (N_parts * (3 : ℝ) ^ d_dep *
        (d_E * C_v + |K_field| + 1)) * 100 := by positivity
    have hterm_nn : 0 ≤ (G : ℝ) ^ 400 * (batch G : ℝ) ^ 2 * Real.exp (-(1 : ℝ) * (Real.log (G : ℝ)) ^ 4) := by positivity
    have hNb_nn : (0 : ℝ) ≤ N_parts * (3 : ℝ) ^ (Fintype.card (Parts X Z)) * N_bas * 10 := by positivity
    have h20_15 : (G : ℝ) ^ (-20 : ℤ) ≤ (G : ℝ) ^ (-15 : ℤ) := zpow_le_zpow_right₀ hGr (by decide)
    have hG_380_400 : (G : ℝ) ^ 380 ≤ (G : ℝ) ^ 400 := pow_le_pow_right₀ hGr (by decide)
    refine ⟨by linarith only [h1, hmisc_nn], ?_, ?_, ?_, ?_, ?_, h4, ?_, ?_, ?_, by linarith only [h1, hMd_nn]⟩
    · calc (Fintype.card (Pool.Places T_kit) : ℝ) * (N_parts * (3 : ℝ) ^ d_dep *
            (d_E * C_v + |K_field| + 1)) * 100 ≤ (G : ℝ) := by linarith only [h2, hd_E_pos]
        _ ≤ (G : ℝ) ^ 10 := (pow_one _).symm.trans_le (pow_le_pow_right₀ hGr (by decide))
    · have hG42 : (G : ℝ) ^ 42 ≤ (G : ℝ) ^ 310 := pow_le_pow_right₀ hGr (by decide)
      have hG311 : (G : ℝ) ^ 311 ≤ (G : ℝ) ^ 320 := pow_le_pow_right₀ hGr (by decide)
      have h310_nn : (0 : ℝ) ≤ (G : ℝ) ^ 310 := by positivity
      have hcoe : 4 + 3 * d_E ≤ (G : ℝ) := by linarith only [h2, hK_nn]
      have hm1 := mul_le_mul_of_nonneg_right hcoe h310_nn
      have hm2 := mul_le_mul_of_nonneg_left hG42 (by linarith only [hd_E_pos] : (0 : ℝ) ≤ 3 * d_E)
      have hpeq : (G : ℝ) * (G : ℝ) ^ 310 = (G : ℝ) ^ 311 := by ring
      linarith only [hm1, hm2, hpeq, hG311]
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hNb_nn]) hterm_nn).trans (h3.trans h20_15)
    · have ht380 : (G : ℝ) ^ 380 * (batch G : ℝ) ^ 2 * Real.exp (-(1 : ℝ) * (Real.log (G : ℝ)) ^ 4) ≤
          (G : ℝ) ^ 400 * (batch G : ℝ) ^ 2 * Real.exp (-(1 : ℝ) * (Real.log (G : ℝ)) ^ 4) := by gcongr
      calc N_parts * (3 : ℝ) ^ (Fintype.card (Parts X Z)) * N_bas * 10 * (G : ℝ) ^ 380 *
              (batch G : ℝ) ^ 2 * Real.exp (-(1 : ℝ) * (Real.log (G : ℝ)) ^ 4)
          = (N_parts * (3 : ℝ) ^ (Fintype.card (Parts X Z)) * N_bas * 10) *
              ((G : ℝ) ^ 380 * (batch G : ℝ) ^ 2 * Real.exp (-(1 : ℝ) * (Real.log (G : ℝ)) ^ 4)) := by ring
        _ ≤ (N_parts * (3 : ℝ) ^ (Fintype.card (Parts X Z)) * N_bas * 10) *
              ((G : ℝ) ^ 400 * (batch G : ℝ) ^ 2 * Real.exp (-(1 : ℝ) * (Real.log (G : ℝ)) ^ 4)) :=
              mul_le_mul_of_nonneg_left ht380 hNb_nn
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hK_step_nn]) hterm_nn
        _ ≤ (G : ℝ) ^ (-20 : ℤ) := h3
    · exact ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hK_step_nn, hNb_nn]) hterm_nn)).trans
        (h3.trans h20_15)
    · rw [le_div_iff₀ hd_E_pos, mul_comm]; simpa [C_arch_big, mul_assoc] using h5
    · have hG1 : (1 : ℝ) ≤ (G : ℝ) ^ 6 := one_le_pow₀ hGr
      have hG1_6 : (G : ℝ) ≤ (G : ℝ) ^ 6 := (pow_one _).symm.trans_le (pow_le_pow_right₀ hGr (by decide))
      have hG4_6 : (G : ℝ) ^ 4 ≤ (G : ℝ) ^ 6 := pow_le_pow_right₀ hGr (by decide)
      have hlf : 0 ≤ Real.log (Nat.factorial r₄ : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos r₄)
      have hlr : 0 ≤ Real.log (r₄ : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos r₄)
      have hrc : 0 ≤ Real.log (max 1 (ModO.repConstant b_std)) := Real.log_nonneg (le_max_left _ _)
      have hNm_nn : (0 : ℝ) ≤ ((N_menu + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hle_c : Real.log (max 1 (ModO.repConstant b_std)) + ((N_menu + 1 : ℕ) : ℝ) * ((G : ℝ) ^ 6 + 1) +
          (G : ℝ) * (d_E * (Real.log (Nat.factorial r₄ : ℝ) + (r₄ : ℝ) * (3 * (2 * (G : ℝ)) ^ 3)) +
            Real.log (r₄ : ℝ) + 1) ≤ C_room * (G : ℝ) ^ 6 := by
        dsimp only [C_room]
        have a1 := mul_le_mul_of_nonneg_left hG1 hrc
        have a2 := mul_le_mul_of_nonneg_left (by linarith only [hG1] : (G : ℝ) ^ 6 + 1 ≤ 2 * (G : ℝ) ^ 6) hNm_nn
        have a3 := mul_le_mul_of_nonneg_left hG1_6 (mul_nonneg hd_E_pos.le hlf)
        have a4 := mul_le_mul_of_nonneg_left hG4_6 (by positivity : (0 : ℝ) ≤ d_E * (r₄ : ℝ) * 24)
        have a5 := mul_le_mul_of_nonneg_left hG1_6 hlr
        have h3eq : (G : ℝ) * (d_E * ((r₄ : ℝ) * (3 * (2 * (G : ℝ)) ^ 3))) = d_E * (r₄ : ℝ) * 24 * (G : ℝ) ^ 4 := by ring
        linarith only [a1, a2, a3, a4, a5, h3eq, hG1_6]
      have hCr : C_room ≤ (G : ℝ) := (le_max_right (0 : ℝ) C_room).trans (by linarith only [h6, le_max_left (0 : ℝ) C_pr])
      exact hle_c.trans ((mul_le_mul_of_nonneg_right hCr (by positivity)).trans
        (by rw [← pow_succ']; exact pow_le_pow_right₀ hGr (by decide)))
    · have hlf : 0 ≤ Real.log (Nat.factorial r₄ : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos r₄)
      have hlr : 0 ≤ Real.log (r₄ : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos r₄)
      have hrc : 0 ≤ Real.log (max 1 (ModO.repConstant b_std)) := Real.log_nonneg (le_max_left _ _)
      have hNm_nn : (0 : ℝ) ≤ ((N_menu + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hG3 : (1 : ℝ) ≤ (G : ℝ) ^ 3 := one_le_pow₀ hGr
      have hG13 : (G : ℝ) ≤ (G : ℝ) ^ 3 := (pow_one _).symm.trans_le (pow_le_pow_right₀ hGr (by decide))
      have hG23 : (G : ℝ) ^ 2 ≤ (G : ℝ) ^ 3 := pow_le_pow_right₀ hGr (by decide)
      have hG40 : (G : ℝ) ^ 40 ≤ (G : ℝ) ^ 41 := pow_le_pow_right₀ hGr (by decide)
      have hG4_41 : (G : ℝ) ^ 4 ≤ (G : ℝ) ^ 41 := pow_le_pow_right₀ hGr (by decide)
      have hG2_41 : (G : ℝ) ^ 2 ≤ (G : ℝ) ^ 41 := pow_le_pow_right₀ hGr (by decide)
      have hinv_le : (G : ℝ) + d_E * (Real.log (Nat.factorial r₄ : ℝ) + (r₄ : ℝ) * (3 * (2 * (G : ℝ)) ^ 3)) +
          Real.log (r₄ : ℝ) + 1 ≤ (2 + C_room) * (G : ℝ) ^ 3 := by
        dsimp only [C_room]
        have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG3 hlf) hd_E_pos.le
        have a2 := mul_le_mul_of_nonneg_left hG3 hlr
        have a3 : (0 : ℝ) ≤ (Real.log (max 1 (ModO.repConstant b_std)) + 2 * ((N_menu + 1 : ℕ) : ℝ)) * (G : ℝ) ^ 3 := by positivity
        have heq : d_E * ((r₄ : ℝ) * (3 * (2 * (G : ℝ)) ^ 3)) = d_E * (24 * (r₄ : ℝ)) * (G : ℝ) ^ 3 := by ring
        linarith only [hG13, hG3, a1, a2, a3, heq]
      have hCp : C_pr ≤ (G : ℝ) := (le_max_right (0 : ℝ) C_pr).trans (by linarith only [h6, le_max_left (0 : ℝ) C_room])
      have hinner : d_E * ((G : ℝ) + d_E * (Real.log (Nat.factorial r₄ : ℝ) + (r₄ : ℝ) * (3 * (2 * (G : ℝ)) ^ 3)) +
            Real.log (r₄ : ℝ) + 1) + (r₄ : ℝ) * ((N_menu : ℝ) *
            ((G : ℝ) ^ 2 * N_gal * meshMaxVol A + N_parts * N_gal * (G : ℝ))) ≤
          (d_E * (2 + C_room) + (r₄ : ℝ) * ((N_menu : ℝ) * (N_gal * meshMaxVol A + N_parts * N_gal + 1))) *
            (G : ℝ) ^ 3 := by
        have h1' := mul_le_mul_of_nonneg_left hinv_le hd_E_pos.le
        have hmA : 0 ≤ meshMaxVol A := meshMaxVol_nonneg A
        have h2a := mul_le_mul_of_nonneg_right hG23 (by positivity : (0 : ℝ) ≤ N_gal * meshMaxVol A)
        have h2b := mul_le_mul_of_nonneg_left hG13 (by positivity : (0 : ℝ) ≤ N_parts * N_gal)
        have h2' : (G : ℝ) ^ 2 * N_gal * meshMaxVol A + N_parts * N_gal * (G : ℝ) ≤
            (N_gal * meshMaxVol A + N_parts * N_gal + 1) * (G : ℝ) ^ 3 := by linarith only [h2a, h2b, hG3]
        have h3' := mul_le_mul_of_nonneg_left h2' (by positivity : (0 : ℝ) ≤ (r₄ : ℝ) * (N_menu : ℝ))
        linarith only [h1', h3']
      have htot : d_E * ((G : ℝ) ^ 41 + (G : ℝ) ^ 40) +
          (G : ℝ) * (2 * ((r₄ : ℝ) + 1) * (d_E * ((G : ℝ) +
            d_E * (Real.log (Nat.factorial r₄ : ℝ) + (r₄ : ℝ) * (3 * (2 * (G : ℝ)) ^ 3)) +
            Real.log (r₄ : ℝ) + 1) + (r₄ : ℝ) * ((N_menu : ℝ) *
            ((G : ℝ) ^ 2 * N_gal * meshMaxVol A + N_parts * N_gal * (G : ℝ)))) +
            (r₄ : ℝ) * d_E * (G : ℝ)) ≤ C_pr * (G : ℝ) ^ 41 := by
        dsimp only [C_pr]
        have t1 := mul_le_mul_of_nonneg_left hG40 hd_E_pos.le
        have hCr_nn : 0 ≤ C_room := by dsimp only [C_room]; positivity
        have hmA : 0 ≤ meshMaxVol A := meshMaxVol_nonneg A
        have t2a := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (G : ℝ) * (2 * ((r₄ : ℝ) + 1)))
        have t2b := mul_le_mul_of_nonneg_left hG4_41 (by positivity :
          (0 : ℝ) ≤ 2 * ((r₄ : ℝ) + 1) * (d_E * (2 + C_room) + (r₄ : ℝ) * ((N_menu : ℝ) * (N_gal * meshMaxVol A + N_parts * N_gal + 1))))
        have t3 := mul_le_mul_of_nonneg_left hG2_41 (by positivity : (0 : ℝ) ≤ (r₄ : ℝ) * d_E)
        have hg4eq : (G : ℝ) * (G : ℝ) ^ 3 = (G : ℝ) ^ 4 := by ring
        have hg2eq : (G : ℝ) * ((r₄ : ℝ) * d_E * (G : ℝ)) = (r₄ : ℝ) * d_E * (G : ℝ) ^ 2 := by ring
        linarith only [t1, t2a, t2b, t3, hg4eq, hg2eq]
      exact htot.trans ((mul_le_mul_of_nonneg_right hCp (by positivity)).trans_eq (by ring))
  -- g-level asymptotic bundle (G = g^8)
  have hG_orb : ∀ᶠ G : ℕ in atTop,
      Split.Wide E r₂ δ_r (2 * (G : ℝ)) ∧
      ∀ (σ : Type) [Fintype σ], (Fintype.card σ : ℝ) ≤ (G : ℝ) ^ 2 →
      ∀ v : FinPlace E, (G : ℝ) ^ 6 < Real.log v.resPrime.val →
        (2 * Real.exp (3 * (2 * (G : ℝ)) ^ 3)) ^ (3 ^ r₄ * Module.finrank ℚ E) < (v.resPrime.val : ℝ) ∧
        ∃ ρ : σ × Fin r₂ → FinPlace E,
          (∀ i, ((ρ i).resPrime.val : ℝ) ∈ Set.Icc (Real.exp ((2 * (G : ℝ)) ^ 3)) (Real.exp (2 * (2 * (G : ℝ)) ^ 3))) ∧
          (∀ N : ℕ, Half.noise v ρ N ≤ Half.noiseCap v N) ∧
          ∀ L : ℕ, Half.Orbit v ρ (Carry.support T ^ L) ∧
            (Carry.support T ^ L).Coprime v.resPrime.val ∧ 0 < Carry.support T ^ L :=
    tendsto_natCast_atTop_atTop.eventually (Half.select_orbit T r₂ hδ_r_pos)
  have hov_nn : 0 ≤ overhead E := by
    unfold Calibration.overhead
    exact Finset.sum_nonneg fun _ _ => add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hG_rem_prep : ∀ᶠ g : ℕ in atTop,
      let G := g ^ 8
      (2 : ℝ) * H_s ≤ (g : ℝ) ∧
      (overhead E + (Real.log (G : ℝ)) ^ 13) ≤ (g : ℝ) ∧
      (4 : ℝ) * (r₄ : ℝ) / ξ ≤ (G : ℝ) ∧
      (4 : ℝ) * (H_s / (ξ / 2)) * (r₂ : ℝ) * (4 * H_s + 6) ≤ (g : ℝ) ∧
      (rk : ℝ) * (4 * H_s + 6) ≤ (g : ℝ) ∧
      (H_s / 2) * (r₂ : ℝ) * (1 / ξ) ≤ (g : ℝ) ^ 15 := by
    have hlogg : ∀ᶠ g : ℕ in atTop, overhead E + (8 * Real.log (g : ℝ)) ^ 13 ≤ (g : ℝ) := by
      filter_upwards [eventually_log_pow_le_rpow 13 (c := 2 * (8 : ℝ) ^ 13) (α := 1) zero_lt_one,
        eventually_const_le_pow (2 * overhead E) zero_lt_one] with g h1 h2
      simp only [Real.rpow_one, pow_one] at h1 h2
      rw [mul_pow]; linarith
    filter_upwards [
      eventually_ge_atTop (2 : ℕ),
      eventually_const_le_pow (2 * H_s + 4 * (r₄ : ℝ) / ξ +
        4 * (H_s / (ξ / 2)) * (r₂ : ℝ) * (4 * H_s + 6) +
        (rk : ℝ) * (4 * H_s + 6) + (H_s / 2) * (r₂ : ℝ) / ξ) zero_lt_one,
      hlogg
    ] with g hg2 hc hl
    simp only [pow_one] at hc
    have hgr : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    have hGr : (g : ℝ) ≤ ((g ^ 8 : ℕ) : ℝ) := by
      push_cast; exact (pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith) (by decide))
    have hlog_eq : Real.log ((g ^ 8 : ℕ) : ℝ) = 8 * Real.log (g : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; norm_num
    have p1 : (0 : ℝ) ≤ 2 * H_s := by positivity
    have p2 : (0 : ℝ) ≤ 4 * (r₄ : ℝ) / ξ := by positivity
    have p3 : (0 : ℝ) ≤ 4 * (H_s / (ξ / 2)) * (r₂ : ℝ) * (4 * H_s + 6) := by positivity
    have p4 : (0 : ℝ) ≤ (rk : ℝ) * (4 * H_s + 6) := by positivity
    have p5 : (0 : ℝ) ≤ (H_s / 2) * (r₂ : ℝ) / ξ := by positivity
    refine ⟨by linarith only [hc, p2, p3, p4, p5],
      by rwa [hlog_eq],
      by linarith only [hc, hGr, p1, p3, p4, p5],
      by linarith only [hc, p1, p2, p4, p5],
      by linarith only [hc, p1, p2, p3, p5],
      ?_⟩
    have : (H_s / 2) * (r₂ : ℝ) * (1 / ξ) ≤ (g : ℝ) := by
      rw [← div_eq_mul_one_div]
      linarith only [hc, p1, p2, p3, p4]
    exact this.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith) (by decide)))
  filter_upwards [
    eventually_ge_atTop (2 : ℕ),
    eventually_pow8 halloc,
    eventually_pow8 hfil_log,
    eventually_pow8 hkit_ev,
    eventually_pow8 hG_basic,
    eventually_pow8 hG_grid,
    eventually_pow8 (eventually_narrow (maxDepth (Bool × Cell X) Z z_pow)),
    eventually_pow8 hG_pad,
    eventually_pow8 hG_decay,
    eventually_pow8 hG_orb,
    hG_rem_prep,
    eventually_pow8 (eventually_const_le_pow C_alloc zero_lt_one),
    eventually_pow8 (eventually_const_le_pow (Shadow.multCost b_std) zero_lt_one),
    eventually_pow8 (eventually_const_le_pow (Real.log (2 * C_b1)) zero_lt_one),
    eventually_pow8 (eventually_const_le_pow (Real.log (max 1 (C_b1 * max 1 (B_arch * (Carry.support T_kit : ℝ) ^ 2)))) zero_lt_one),
    eventually_pow8 (eventually_const_le_pow (Real.log (max 1 C_b)) zero_lt_one),
    eventually_pow8 (eventually_const_le_pow (C_b1 * max 1 B_arch) zero_lt_one),
    eventually_pow8 (eventually_const_le_pow C_b1 zero_lt_one),
    eventually_pow8 (eventually_const_le_pow N_parts zero_lt_one),
    eventually_pow8 (eventually_const_le_pow (3 * d_E) zero_lt_one),
    eventually_pow8 (eventually_const_le_pow 100 zero_lt_one),
    eventually_pow8 (eventually_const_le_pow (meshMaxVol A) zero_lt_one),
    eventual_gap hHs_pos.le hη_pos 84,
    tendsto_natCast_atTop_atTop.eventually (growth H_s hHs_pos.le 84)
  ] with g hg2 hallocG hfilG hkitG hbasG hgridG hN hpadG hdecG horbG hremp hCallG hmc hlog2C hlogδC hlog1C hcb_le hcb1 hNpG hd3G h100G hmesh_G hevgap hgrow
  dsimp only at hallocG hfilG hkitG hbasG hgridG hN hpadG hdecG horbG hremp ⊢
  set G : ℕ := g ^ 8 with hG_def
  simp only [pow_one] at hCallG hmc hlog2C hlogδC hlog1C hcb_le hcb1 hNpG hd3G h100G hmesh_G
  obtain ⟨v_kit, d_kit, C_kit, hv_not, hv_e, hv_f, hv_lo, hv_hi, hd_pos, hd_le, hC_pos, hC_le, ⟨r_kit⟩⟩ := hkitG
  obtain ⟨hG4, hlog10, hG_quad, h_eps, h_eps10, hlogt8, hKsup2, hKsup8, hCv2, hCv8, hKport, hKbase⟩ := hbasG
  obtain ⟨hRp_q, hlogtop, hLfilG, hKD_G, hbmin_G, hW_top, hpref_40, hdep_300, hb1, hb600, hlogb⟩ := hgridG
  obtain ⟨hdep_eta, h2dep_eps, heta_half⟩ := hpadG
  obtain ⟨hMmult, hpool10, h310, hdec_kstep, hdec_nparts, hdec_plain, hdec_eps, hdec_arch, hdec_room, hdec_pr, hdec_misc⟩ := hdecG
  obtain ⟨ha_wide, horb_fn⟩ := horbG
  obtain ⟨h2Hs, hov_g, hr4_xi, hsec_g, hrk_g, hhe_g⟩ := hremp
  refine ⟨v_kit.resPrime, fun p hp => ?_⟩
  haveI : NeZero (G ^ 2) := ⟨by positivity⟩
  haveI : NeZero (batch G) := ⟨by
    intro h0; rw [h0] at hb1; norm_num at hb1⟩
  have hGr : (4 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG4
  have hG_pos : (0 : ℝ) < (G : ℝ) := by linarith only [hGr]
  have hG1 : (1 : ℝ) ≤ (G : ℝ) := by linarith only [hGr]
  have hlog1 : 1 ≤ Real.log (G : ℝ) := by linarith only [hlog10]
  have hgr : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
  have hG_r_eq : (G : ℝ) = (g : ℝ) ^ 8 := by rw [hG_def]; push_cast; rfl
  let a_yg : ∀ (y : Parts X Z) (g_a : Gal(E/ℚ)),
      Allocation E C_alloc D_alloc G (Module.finrank ℚ E) (p none) (ordinary p) (symVol A y g_a) :=
    fun y g_a => (hallocG (p none) p (fun i => ⟨(hp (some i)).2.2.1, (hp (some i)).2.2.2.1⟩) y g_a).some
  let R_p : ℝ := (k₁ : ℝ) * (Real.log (G : ℝ)) ^ 8 + 1 + meshMaxVol A
  have hRp_nn : 0 ≤ R_p := by
    have h8 := pow_nonneg (show (0 : ℝ) ≤ Real.log (G : ℝ) by linarith only [hlog1]) 8
    have hk : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg _
    have hm := meshMaxVol_nonneg A
    have hp := mul_nonneg hk h8
    dsimp only [R_p]; linarith only [hm, hp]
  have hR_sharp (s : Fin k₁) : Real.log ((p (some s)).val : ℝ) ≤
      (k₁ : ℝ) * (Real.log (G : ℝ)) ^ 8 + 1 := by
    have hlt := (hp (some s)).2.2.2.1
    have hs : (s.val + 1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast s.isLt
    exact hlt.le.trans (add_le_add_left (mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ (Real.log (G : ℝ)) ^ 8)) 1)
  have hR_s (s : Fin k₁) : Real.log ((p (some s)).val : ℝ) ≤ R_p :=
    (hR_sharp s).trans (le_add_of_nonneg_right (meshMaxVol_nonneg A))
  have hOrd_bound (s : Fin k₁) : (Real.log (G : ℝ)) ^ 8 ≤ ordinary p s :=
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg s.val))).trans
      (hp (some s)).2.2.1.le
  have hord_pos (s : Fin k₁) : 1 ≤ ordinary p s := (one_le_pow₀ hlog1).trans (hOrd_bound s)
  have hincr_le : ∀ y g_a (j : Fin (Fintype.card J_sym)),
      PrimeSplit.increment (ordinary p) (symVol A y g_a) j ≤ R_p := fun y g_a j => by
    unfold PrimeSplit.increment
    have h1 := hR_sharp j.succ
    have h2 := hord_pos j.castSucc
    have h3 := symVol_nonneg A y g_a j.succ
    have h4 := symVol_le_meshMaxVol A y g_a j.castSucc
    dsimp [ordinary] at h2
    dsimp only [ordinary, R_p]; linarith only [h1,h2,h3,h4]
  have hw_le_Rp : ∀ y g_a j i, (a_yg y g_a).w j i ≤ R_p := fun y g_a j i => by
    have hnn : ∀ i', 0 ≤ (a_yg y g_a).w j i' := fun i' => by
      have hv := ((a_yg y g_a).valid j i').2.2
      exact (Real.log_nonneg (by exact_mod_cast ((a_yg y g_a).p j i').property.pos)).trans hv.2.1
    have hle := Finset.single_le_sum (fun i' _ => hnn i') (Finset.mem_univ i)
    rw [(a_yg y g_a).total j] at hle
    have hd : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have h0 := (le_div_iff₀ hd).mp ((hnn i).trans hle)
    exact hle.trans ((div_le_self (by linarith only [h0])
      (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := E)))).trans (hincr_le y g_a j))
  have hR_a : ∀ y g_a j i, Real.log (((a_yg y g_a).p j i).val : ℝ) ≤ R_p := fun y g_a j i =>
    ((a_yg y g_a).valid j i).2.2.2.1.trans (hw_le_Rp y g_a j i)
  have hsup_lt_s : ∀ s : Fin k₁, Carry.support T_kit < (p (some s)).val := fun s => by
    have hgt := (hp (some s)).2.2.1
    dsimp [periodTarget] at hgt
    have : Real.log (Carry.support T_kit : ℝ) < Real.log ((p (some s)).val : ℝ) := by
      have h8 := pow_nonneg (show (0 : ℝ) ≤ Real.log (G : ℝ) by linarith only [hlog1]) 8
      have hm := mul_nonneg (show (0 : ℝ) ≤ (s.val : ℝ) from Nat.cast_nonneg _) h8
      have hK : Real.log (Carry.support T_kit : ℝ) ≤ (Real.log (G : ℝ)) ^ 8 := hKsup8
      linarith only [hgt, hK, hm]
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast Carry.support_pos T_kit)
      (by exact_mod_cast (p (some s)).property.pos)).mp this
  have hsup_lt_a : ∀ y g_a j i, Carry.support T_kit < ((a_yg y g_a).p j i).val := fun y g_a j i => by
    have hgt := ((a_yg y g_a).valid j i).2.2.1
    have : Real.log (Carry.support T_kit : ℝ) < Real.log (((a_yg y g_a).p j i).val : ℝ) := lt_of_le_of_lt hKsup2 hgt
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast Carry.support_pos T_kit)
      (by exact_mod_cast ((a_yg y g_a).p j i).property.pos)).mp this
  have hv_lt_p : ∀ j, v_kit.resPrime.val < (p j).val := fun j => by
    have hgt := (hp j).2.2.1
    have hlt : Real.log (v_kit.resPrime.val : ℝ) < Real.log ((p j).val : ℝ) := by
      cases j with
      | none =>
        dsimp [periodTarget] at hgt
        have hpow := pow_le_pow_right₀ hG1 (by decide : 2 ≤ 6)
        nlinarith only [hGr,hCv2,hG_quad,hpow,hgt,hv_hi]
      | some s =>
        dsimp [periodTarget] at hgt
        exact (hv_hi.trans (hCv8.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg s.val))))).trans_lt hgt
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast v_kit.resPrime.property.pos)
      (by exact_mod_cast (p j).property.pos)).mp hlt
  have hv_lt_a : ∀ y g_a j i, v_kit.resPrime.val < ((a_yg y g_a).p j i).val := fun y g_a j i => by
    have hgt := ((a_yg y g_a).valid j i).2.2.1
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast v_kit.resPrime.property.pos)
      (by exact_mod_cast ((a_yg y g_a).p j i).property.pos)).mp (lt_of_le_of_lt (hv_hi.trans hCv2) hgt)
  let B : GridAllocBase A n_coord G (G ^ 2) (batch G) C_alloc C₀ D_alloc T_kit :=
    { e_rk := e_rk
      hm₁ := inferInstance
      hn_kit := inferInstance
      hG := hG4
      p := p
      a_yg := a_yg
      hp_elig := fun s => (hp (some s)).2.1
      hr_ord := zero_lt_one.trans_le (hord_pos 0)
      hT := hlogt8.trans (hOrd_bound 0)
      hord := fun s => (hR_s s).trans hRp_q
      hincr := fun y g_a j => by
        have hd : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
        have hnn (i' : Fin ((a_yg y g_a).n j)) : 0 ≤ (a_yg y g_a).w j i' :=
          (Real.log_nonneg (by exact_mod_cast ((a_yg y g_a).p j i').property.pos)).trans ((a_yg y g_a).valid j i').2.2.2.1
        have hs := Finset.sum_nonneg (s:=Finset.univ) fun i' _ => hnn i'
        rw [(a_yg y g_a).total j] at hs
        have hinc := (le_div_iff₀ hd).mp hs
        rw [zero_mul] at hinc
        exact (div_le_self hinc (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := E)))).trans
          ((hincr_le y g_a j).trans (by linarith only [hRp_q,hG_pos]))
      hlog_G := hlog1
      hG_quad := hG_quad
      h_eps := h_eps
      h_eps10 := h_eps10
      hport := fun y => by
        have hle := Finset.single_le_sum (f := fun y' => |Real.log (portion y')|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
        rw [neg_div]; exact (abs_le.mp (hle.trans hKport)).1
      t_top := (G : ℝ) ^ 300
      ht_top := by positivity
      hlog_top := by rw [Real.log_pow]; norm_num; nlinarith only [hlogtop,hRp_nn,h_eps10, eps_pos G]
      hlog_cyc := fun y g_a j i => by
        rw [Real.log_pow]; norm_num
        have := hw_le_Rp y g_a j i
        have : eps G ≤ 1 := by nlinarith only [h_eps10, eps_pos G]
        linarith only [hw_le_Rp y g_a j i,hlogtop,this,hG_pos]
      hs_log := fun s => hord_pos s
      ha_log := fun y g_a j i => by
        have := ((a_yg y g_a).valid j i).2.2.1; nlinarith only [this,hlog1]
      h_sup_lt := hsup_lt_s
      h_sup_alloc := hsup_lt_a }
  have hf₁_log : (fillerCount A a_yg : ℝ) ≤ L_fil * (Real.log (G : ℝ)) ^ 4 := hfilG a_yg
  have hf₁_le : fillerCount A a_yg ≤ G := by exact_mod_cast hf₁_log.trans hLfilG
  have hsize : G * (G ^ 2 + fillerCount A a_yg) ≤ G ^ 4 := by
    have h1 : G ^ 2 + fillerCount A a_yg ≤ G ^ 2 + G ^ 2 :=
      Nat.add_le_add_left (hf₁_le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) G)) _
    have h2 : G ^ 2 + G ^ 2 ≤ G * G ^ 2 := by
      rw [show G ^ 2 + G ^ 2 = 2 * G ^ 2 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    calc G * (G ^ 2 + fillerCount A a_yg) ≤ G * (G * G ^ 2) := Nat.mul_le_mul_left _ (h1.trans h2)
      _ = G ^ 4 := by ring
  let v_per : FinPlace E := (cycles (hp none).2.1 (1 : Gal(E/ℚ))).choose 1
  have hv_per_spec := ((cycles (hp none).2.1 (1 : Gal(E/ℚ))).choose_spec.choose_spec.choose_spec.2.2 1)
  have hv_per_log : (G : ℝ) ^ 6 < Real.log (v_per.resPrime.val : ℝ) ∧
      Real.log (v_per.resPrime.val : ℝ) < (G : ℝ) ^ 6 + 1 := by
    rw [hv_per_spec.1]; exact ⟨(hp none).2.2.1, (hp none).2.2.2.1⟩
  obtain ⟨hv_per_big, ρ, hρ_range, hρ_noise, hρ_orbit⟩ :=
    horb_fn (Fin (G ^ 2)) (by simp) v_per hv_per_log.1
  let step_v : ℝ := (denom : ℝ) * Real.log (v_kit.resPrime.val : ℝ)
  have hstep_lo : 2 < step_v := by
    dsimp [step_v]; nlinarith only [hv_lo,show (1 : ℝ) ≤ (denom : ℝ) by exact_mod_cast hden_pos]
  have hstep_hi : step_v ≤ (denom : ℝ) * (C_v * Real.log (G : ℝ)) :=
    mul_le_mul_of_nonneg_left hv_hi hden_r.le
  let D₀_r : ℝ := (K_D : ℝ) * step_v
  have hD₀_pos : 0 < D₀_r := mul_pos (Nat.cast_pos.mpr hKD_pos) (by linarith only [hstep_lo])
  have hD₀_req : D₀_req ≤ D₀_r := by
    have h1 : D₀_req ≤ (K_D : ℝ) := (le_max_right 0 D₀_req).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
    dsimp [D₀_r]; exact h1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hstep_lo]))
  have hD₀_le : D₀_r ≤ (G : ℝ) :=
    (mul_le_mul_of_nonneg_left hstep_hi (Nat.cast_nonneg _)).trans hKD_G
  let b_min : ℕ := b_start + (τ_fn G + 1 + a_step) * l_step + 1
  have hb_min_le : b_min ≤ G ^ 39 := by exact_mod_cast hbmin_G
  let W_0 : ℝ :=
    (1 + ((G ^ 40 : ℕ) : ℝ) + (G : ℝ) * (K_D : ℝ)) * step_v +
      ((denom : ℝ) * (b_min : ℝ)) * K_sup +
      Shear.unitWidth (batch G) (denom * d_kit) v_kit.resPrime.val
  have huw_nn : 0 ≤ Shear.unitWidth (batch G) (denom * d_kit) v_kit.resPrime.val := by
    unfold Shear.unitWidth
    have : 0 ≤ Real.log (v_kit.resPrime.val : ℝ) := by linarith only [hv_lo]
    positivity
  have huw_le : Shear.unitWidth (batch G) (denom * d_kit) v_kit.resPrime.val ≤ step_v :=
    (unitWidth_le_log hd_le v_kit.resPrime.property.pos).trans
      (le_mul_of_one_le_left (by linarith only [hv_lo]) (by exact_mod_cast hden_pos))
  have hW₀_lo : (G : ℝ) ^ 40 ≤ W_0 := by
    dsimp [W_0]; push_cast
    nlinarith only [huw_nn,hstep_lo,mul_nonneg hG_pos.le (Nat.cast_nonneg K_D),mul_nonneg (mul_nonneg hden_r.le (Nat.cast_nonneg b_min)) hK_sup_nn,
      show (0 : ℝ) ≤ (G : ℝ) ^ 40 by positivity]
  have hW₀_hi : W_0 ≤ (G : ℝ) ^ 41 := by
    dsimp [W_0]; push_cast
    have hb_r : (b_min : ℝ) ≤ (G : ℝ) ^ 40 := by
      exact_mod_cast hb_min_le.trans (Nat.pow_le_pow_right (by omega) (by decide))
    have h1_40 : (1 : ℝ) ≤ (G : ℝ) ^ 40 := one_le_pow₀ hG1
    have hG_40 : (G : ℝ) ≤ (G : ℝ) ^ 40 := (pow_one _).symm.trans_le (pow_le_pow_right₀ hG1 (by decide))
    have htot : (1 + (G : ℝ) ^ 40 + (G : ℝ) * (K_D : ℝ)) * step_v +
        (denom : ℝ) * (b_min : ℝ) * K_sup + step_v ≤
        ((3 + (K_D : ℝ)) * ((denom : ℝ) * (C_v * Real.log (G : ℝ))) + (denom : ℝ) * K_sup) * (G : ℝ) ^ 40 := by
      have ha : (2 + (G : ℝ) ^ 40 + (G : ℝ) * (K_D : ℝ)) ≤ (3 + (K_D : ℝ)) * (G : ℝ) ^ 40 := by nlinarith only [h1_40, mul_le_mul_of_nonneg_right hG_40 (Nat.cast_nonneg K_D)]
      linarith only [mul_le_mul ha hstep_hi (by linarith only [hstep_lo])
        (by positivity), mul_le_mul_of_nonneg_left hb_r (mul_nonneg hden_r.le hK_sup_nn)]
    linarith only [htot,huw_le,show ((3 + (K_D : ℝ)) * ((denom : ℝ) * (C_v * Real.log (G : ℝ))) + (denom : ℝ) * K_sup) * (G : ℝ) ^ 40 ≤
        (G : ℝ) * (G : ℝ) ^ 40 by exact mul_le_mul_of_nonneg_right hW_top (by positivity), show (G : ℝ) * (G : ℝ) ^ 40 = (G : ℝ) ^ 41 by ring]
  let a₀_f := coordA (G:=G) (r₄:=r₄) denom v_kit.resPrime.val D₀_r (((G ^ 40 : ℕ) : ℝ) * step_v)
    (fun _ => discount rk D₀_r)
  let b₀_f := coordB (G := G) (r₄ := r₄) b_min
  have ha₀_le : ∀ q, a₀_f q ≤ 1 + G * K_D + G ^ 40 := fun q => by
    dsimp only [a₀_f,D₀_r,step_v]; rw [coordA_exact_nat (G := G) (w := rk) denom v_kit.resPrime.val K_D (G ^ 40) hden_pos (by linarith only [hv_lo])]
    have hs : (∑ r : Fin G, if isReserveCoord (q r) then 0 else K_D) ≤ G * K_D := by
      refine (Finset.sum_le_sum (g:=fun _ => K_D) fun r _ => by split_ifs <;> omega).trans ?_
      simp [Finset.sum_const]
    omega
  have hext_le : ∀ q (i : Pool.Places T_kit),
      (poolKit_fullExtent r_kit (a₀_f q) (b₀_f q) i : ℝ) ≤ (G : ℝ) ^ 42 * (batch G : ℝ) := fun q i => by
    have ht := poolKit_fullExtent_tight r_kit (a₀_f q) (b₀_f q) i
    dsimp only at ht
    have htr : (poolKit_fullExtent r_kit (a₀_f q) (b₀_f q) i : ℝ) ≤
        (M_mult * denom : ℝ) * ((a₀_f q : ℝ) + (b₀_f q : ℝ) + 1) * (batch G : ℝ) := by exact_mod_cast ht
    have hKD_r : (K_D : ℝ) ≤ (G : ℝ) := by
      exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hstep_lo] : 1 ≤ step_v)).trans hD₀_le
    have hsum : (a₀_f q : ℝ) + (b₀_f q : ℝ) + 1 ≤ 4 * (G : ℝ) ^ 41 := by
      have ha_r : (a₀_f q : ℝ) ≤ 1 + (G : ℝ) * (K_D : ℝ) + (G : ℝ) ^ 40 := by exact_mod_cast ha₀_le q
      have hb_r : (b₀_f q : ℝ) ≤ (G : ℝ) ^ 39 := by exact_mod_cast hb_min_le
      linarith only [ha_r,hb_r,mul_le_mul_of_nonneg_left hKD_r hG_pos.le,mul_le_mul_of_nonneg_right hGr (pow_nonneg hG_pos.le 40),one_le_pow₀ hG1 (n := 40), pow_le_pow_right₀ hG1 (by decide : 39 ≤ 40),
        pow_le_pow_right₀ hG1 (by decide : 2 ≤ 40), pow_le_pow_right₀ hG1 (by decide : 40 ≤ 41)]
    calc (poolKit_fullExtent r_kit (a₀_f q) (b₀_f q) i : ℝ)
        ≤ ((M_mult * denom : ℝ) * 4) * (G : ℝ) ^ 41 * (batch G : ℝ) := htr.trans (by rw [mul_assoc (M_mult * denom : ℝ) 4]; gcongr)
      _ ≤ (G : ℝ) * (G : ℝ) ^ 41 * (batch G : ℝ) := by gcongr
      _ = (G : ℝ) ^ 42 * (batch G : ℝ) := by ring
  have hAq_exact : ∀ q, Pool.amount v_kit T_kit (batch G) (denom * d_kit) (denom * a₀_f q) (denom * b₀_f q) =
      W_0 + ∑ r : Fin G, discount rk D₀_r (q r) :=
    coordA_exact_amount (G:=G) (w:=rk) (v_kit:=v_kit) (T_kit:=T_kit) (J₀ := Bool × Cell X) (Z₀ := Z) (n_kit := batch G) (d_kit := d_kit)
      (b_min := b_min) (K_D := K_D) (K_shift := G ^ 40) (by linarith only [hv_lo])
  have hAq_le : ∀ q, Pool.amount v_kit T_kit (batch G) (denom * d_kit) (denom * a₀_f q) (denom * b₀_f q) ≤ (G : ℝ) ^ 41 :=
    fun q => by
      rw [hAq_exact q]
      linarith only [Finset.sum_nonpos (s := Finset.univ) fun r _ => (discount_bounds rk hD₀_pos.le (q r)).2, hW₀_hi]
  have hη_lt : etaCirc G < 1 := by linarith only [heta_half]
  have hpad_z : (Calendar.pad G).z ≤ (1 - etaCirc G) ^ d_dep := by
    have h1 : Real.exp (-2 * etaCirc G) ≤ 1 - etaCirc G := by
      have hh := etaCirc_pos G
      have h2 := Real.add_one_le_exp (2 * etaCirc G)
      rw [neg_mul,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
      exact le_trans (by nlinarith only [hh,heta_half] :
        1 ≤ (1 - etaCirc G) * (2 * etaCirc G + 1))
        (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hη_lt.le))
    calc (Calendar.pad G).z = Real.exp (-eps G) := rfl
      _ ≤ Real.exp (-(d_dep : ℝ) * (2 * etaCirc G)) := Real.exp_le_exp.mpr (by linarith only [h2dep_eps])
      _ = (Real.exp (-2 * etaCirc G)) ^ d_dep := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - etaCirc G) ^ d_dep := pow_le_pow_left₀ (Real.exp_pos _).le h1 d_dep
  let F₀ := constFactory E X Z z_pow (batch G) hz_eq (etaCirc G) (etaCirc G)
    (heightCirc G) (ellCirc G) hN le_rfl (heightCirc_nonneg G)
    (ellCirc_nonneg G)
  let F_impl := multiLeafFactory r_kit F₀
  let J := partsJ X Z z_pow (etaCirc G) hz_eq hN
  have hJ_pos : 0 < J.mass := by dsimp [J]; rw [partsJ_mass]; have := hN.pos; positivity
  have hexp_div_J : Real.exp (-(ellCirc G) / 4) / J.mass ≤ 100 * Real.exp (-(1 : ℝ) * (Real.log (G : ℝ)) ^ 4) := by
    have hJm : J.mass = (etaCirc G) ^ 2 / 100 := partsJ_mass X Z z_pow (etaCirc G) hz_eq hN
    rw [hJm, div_div_eq_mul_div, mul_comm, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    unfold ellCirc etaCirc
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    linarith only [pow_nonneg (show 0 ≤ Real.log (G : ℝ) by linarith only [hlog1]) 4]
  have hcd_le : (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) ≤ (d_dep : ℝ) := by
    exact_mod_cast constFactory_depth_le E X Z z_pow (batch G) hz_eq (etaCirc G) (etaCirc G)
      (heightCirc G) (ellCirc G) hN le_rfl (heightCirc_nonneg G)
      (ellCirc_nonneg G)
  have hdepth_eta : (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * etaCirc G * (((G : ℝ) ^ 300 * (batch G : ℝ)) / 2) ≤ 1 := by
    have : (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * etaCirc G * (((G : ℝ) ^ 300 * (batch G : ℝ)) / 2) ≤
        (d_dep : ℝ) * etaCirc G * ((G : ℝ) ^ 300 * (batch G : ℝ)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hcd_le (etaCirc_pos G).le)
        (div_le_self (by positivity) (by norm_num)) (by positivity)
        (mul_nonneg (Nat.cast_nonneg _) (etaCirc_pos G).le)
    exact this.trans hdep_eta
  -- Shared coarse upper bounds for `M_init, M_inc, W_tape, W_step, W_q, W_tot`
  have hW_mat_le : Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit))) ≤
      Real.log (2 * C_b1) + (6 + C_v) * Real.log (G : ℝ) := by
    have hv1 : (1 : ℝ) ≤ (v_kit.resPrime.val : ℝ) := by exact_mod_cast v_kit.resPrime.property.pos
    have hc1 : 1 ≤ C_b1 := le_max_left _ _
    have hv6 : 1 ≤ (G : ℝ) ^ 6 * (v_kit.resPrime.val : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hG1) hv1
    have hge1 : 1 ≤ 2 * C_b1 * ((G : ℝ) ^ 6 * (v_kit.resPrime.val : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hc1) hv6
    have hb : C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit) ≤
        2 * C_b1 * ((G : ℝ) ^ 6 * (v_kit.resPrime.val : ℝ)) := by
      have hh := mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg v_kit.resPrime.val)
      rw [show 2 * C_b1 * ((G : ℝ) ^ 6 * (v_kit.resPrime.val : ℝ)) =
          C_b1 * (2 * ((G : ℝ) ^ 6 * (v_kit.resPrime.val : ℝ))) by ring]
      exact mul_le_mul (le_max_right _ _) (by linarith only [hh,hv6]) (by positivity)
        (zero_le_one.trans hc1)
    have hpos : 0 < 2 * C_b1 := mul_pos (by norm_num) (zero_lt_one.trans_le hc1)
    refine (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (max_le hge1 hb)).trans ?_
    rw [← mul_assoc,Real.log_mul (mul_pos hpos (pow_pos hG_pos _)).ne' (by exact_mod_cast v_kit.resPrime.property.ne_zero),
      Real.log_mul hpos.ne' (pow_ne_zero _ hG_pos.ne'), Real.log_pow]; norm_num; linarith only [hv_hi]
  have hW_δ_le : Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2))) ≤
      Real.log (max 1 (C_b1 * max 1 (B_arch * (Carry.support T_kit : ℝ) ^ 2))) + 2 * C_v * Real.log (G : ℝ) := by
    have hv1 : (1 : ℝ) ≤ (v_kit.resPrime.val : ℝ) := by exact_mod_cast v_kit.resPrime.property.pos
    have hv2 : (1 : ℝ) ≤ (v_kit.resPrime.val : ℝ) ^ 2 := one_le_pow₀ hv1
    have hsup1 : (1 : ℝ) ≤ (Carry.support T_kit : ℝ) := by exact_mod_cast (by omega : 1 ≤ Carry.support T_kit)
    have hprod : max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)) ≤
        max 1 (C_b1 * max 1 (B_arch * (Carry.support T_kit : ℝ) ^ 2)) * (v_kit.resPrime.val : ℝ) ^ 2 := by
      push_cast; rw [mul_pow]
      have h1 : B_arch * ((v_kit.resPrime.val : ℝ) ^ 2 * (Carry.support T_kit : ℝ) ^ 2) ≤
          (B_arch * (Carry.support T_kit : ℝ) ^ 2) * (v_kit.resPrime.val : ℝ) ^ 2 := le_of_eq (by ring)
      have h2 : max 1 (B_arch * ((v_kit.resPrime.val : ℝ) ^ 2 * (Carry.support T_kit : ℝ) ^ 2)) ≤
          max 1 (B_arch * (Carry.support T_kit : ℝ) ^ 2) * (v_kit.resPrime.val : ℝ) ^ 2 :=
        max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hv2)
          (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hv2)
        ((mul_le_mul (le_max_right (1 : ℝ) C_b) h2 (by positivity) (by positivity)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    refine (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hprod).trans ?_
    rw [Real.log_mul (by positivity) (pow_ne_zero _ (by exact_mod_cast v_kit.resPrime.property.ne_zero)),
      Real.log_pow]; norm_num; linarith only [hv_hi]
  have hlogb2 : Real.log (((batch G * batch G : ℕ) : ℝ) + 1) ≤ 4 * (Real.log (G : ℝ)) ^ 2 := by
    have h1 : ((batch G * batch G : ℕ) : ℝ) + 1 ≤ ((batch G : ℝ) + 1) ^ 2 := by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) (batch G)]
    exact (Real.log_le_log (by positivity) h1).trans (by rw [Real.log_pow]; norm_num; linarith only [hlogb])
  have hG_poly_M :
      let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
      let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
      let M_init := W_mat + Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1)
      let M_inc := Real.log (((batch G * batch G : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
        2 * (W_δ + Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1))
      let W_tape := Real.log (max 1 (C_b * (max 1 C_kit +
        (G : ℝ) * ((fillerCount A a_yg + 1 : ℕ) : ℝ) * B_arch))) +
        (G : ℝ) * (R_p + meshMaxVol A) + (G : ℝ) ^ 41 +
        (((fillerCount A a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p)
      let G_pass := Real.log (max 1 C_b) + R_p + max 0 C_alloc + Shadow.multCost b_std + Real.log 2
      let W_step := W_tape + ((fillerCount A a_yg + 1 : ℕ) : ℝ) * G_pass
      M_init ≤ (G : ℝ) ^ 2 ∧ M_inc ≤ (G : ℝ) ^ 2 ∧
      W_tape ≤ (G : ℝ) ^ 42 ∧ W_step ≤ (G : ℝ) ^ 42 ∧
      G_pass ≤ (G : ℝ) ^ 2 := by
    dsimp only
    have hlogG : Real.log (G : ℝ) ≤ (G : ℝ) := Real.log_le_self hG_pos.le
    have h100 : 100 * (G : ℝ) ≤ (G : ℝ)^2 := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right h100G hG_pos.le
    have hca_G : max 0 C_alloc ≤ (G : ℝ) := max_le hG_pos.le hCallG
    have hRpG : R_p ≤ (G : ℝ) := hRp_q.trans (div_le_self hG_pos.le (by norm_num))
    have hf1_r : ((fillerCount A a_yg + 1 : ℕ) : ℝ) ≤ (G : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hf₁_le
    have hMi : Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit))) +
        Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1) ≤ (G : ℝ) ^ 2 := by
      linarith only [h100,hW_mat_le, hlog2C, hmc, hlogb, hG_quad, hlogG, hCv2]
    have hMc : Real.log (((batch G * batch G : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
        2 * (Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2))) +
          Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1)) ≤ (G : ℝ) ^ 2 := by
      linarith only [h100,hW_δ_le, hlogδC, hmc, hlogb, hlogb2, hG_quad, hCv2]
    have hlog2_1 : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hGp : Real.log (max 1 C_b) + R_p + max 0 C_alloc + Shadow.multCost b_std + Real.log 2 ≤ (G : ℝ) ^ 2 := by
      linarith only [hlog1C, hRpG, hca_G, hmc, hlog2_1, h100, hGr]
    have hlt_le : Real.log (max 1 (C_b * (max 1 C_kit + (G : ℝ) * ((fillerCount A a_yg + 1 : ℕ) : ℝ) * B_arch))) ≤ (G : ℝ) ^ 2 := by
      have harg : max 1 (C_b * (max 1 C_kit + (G : ℝ) * ((fillerCount A a_yg + 1 : ℕ) : ℝ) * B_arch)) ≤
          Real.exp ((G : ℝ) ^ 2) := by
        have h1 : C_b * (max 1 C_kit + (G : ℝ) * ((fillerCount A a_yg + 1 : ℕ) : ℝ) * B_arch) ≤
            C_b1 * ((G : ℝ) ^ 6 + 2 * (G : ℝ) ^ 2 * max 1 B_arch) := by
          have hA : max 1 C_kit ≤ (G : ℝ) ^ 6 := max_le (one_le_pow₀ hG1) hC_le
          have hB : (G : ℝ) * ((fillerCount A a_yg + 1 : ℕ) : ℝ) * B_arch ≤ 2 * (G : ℝ) ^ 2 * max 1 B_arch := by
            have hF : (G : ℝ) * ((fillerCount A a_yg + 1 : ℕ) : ℝ) ≤ 2 * (G : ℝ) ^ 2 := by
              nlinarith only [hf1_r, hG1]
            exact mul_le_mul hF (le_max_right _ _) (basisSumSup_nonneg E) (by positivity)
          exact mul_le_mul (le_max_right _ _) (add_le_add hA hB) (by
            have := basisSumSup_nonneg E
            positivity) (zero_le_one.trans (le_max_left _ _))
        have h2 : C_b1 * ((G : ℝ) ^ 6 + 2 * (G : ℝ) ^ 2 * max 1 B_arch) ≤ 3 * (G : ℝ) ^ 7 := by
          linarith only [mul_le_mul_of_nonneg_right hcb1 (pow_nonneg hG_pos.le 6),
            mul_le_mul_of_nonneg_right hcb_le (pow_nonneg hG_pos.le 2),
            pow_le_pow_right₀ hG1 (by decide : 3 ≤ 7)]
        have h3 : (3 : ℝ) * (G : ℝ) ^ 7 ≤ Real.exp (8 * Real.log (G : ℝ)) := by
          rw [show (8 : ℝ) * Real.log (G : ℝ) = Real.log ((G : ℝ) ^ 8) by rw [Real.log_pow]; norm_num,
            Real.exp_log (by positivity)]
          linarith only [mul_le_mul_of_nonneg_right hGr (pow_nonneg hG_pos.le 7), pow_nonneg hG_pos.le 7]
        have h4 : Real.exp (8 * Real.log (G : ℝ)) ≤ Real.exp ((G : ℝ) ^ 2) :=
          Real.exp_le_exp.mpr (by linarith only [hlogG,h100,hGr])
        exact max_le (Real.one_le_exp (sq_nonneg _)) (h1.trans (h2.trans (h3.trans h4)))
      exact (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) harg).trans_eq (Real.log_exp _)
    have hWt : Real.log (max 1 (C_b * (max 1 C_kit + (G : ℝ) * ((fillerCount A a_yg + 1 : ℕ) : ℝ) * B_arch))) +
        (G : ℝ) * (R_p + meshMaxVol A) + (G : ℝ) ^ 41 +
        (((fillerCount A a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p) ≤ 2 * (G : ℝ) ^ 41 := by
      have hF : ((fillerCount A a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) ≤
          (2 * (G : ℝ)) * (2 * (G : ℝ)) := by
        exact mul_le_mul (by linarith only [hf1_r,hGr]) (by linarith only [hRpG,hca_G]) (by positivity) (by positivity)
      linarith only [hlt_le, hF, hRpG, mul_le_mul_of_nonneg_left (add_le_add hRpG hmesh_G) hG_pos.le,
        pow_le_pow_right₀ hG1 (by decide : 3 ≤ 41), mul_le_mul_of_nonneg_right h100G (sq_nonneg (G : ℝ)),h100,hGr]
    have hWs : Real.log (max 1 (C_b * (max 1 C_kit + (G : ℝ) * ((fillerCount A a_yg + 1 : ℕ) : ℝ) * B_arch))) +
        (G : ℝ) * (R_p + meshMaxVol A) + (G : ℝ) ^ 41 +
        (((fillerCount A a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p) +
        ((fillerCount A a_yg + 1 : ℕ) : ℝ) *
          (Real.log (max 1 C_b) + R_p + max 0 C_alloc + Shadow.multCost b_std + Real.log 2) ≤ (G : ℝ) ^ 42 := by
      have hG3 : ((fillerCount A a_yg + 1 : ℕ) : ℝ) * (G : ℝ) ^ 2 ≤ (G : ℝ) ^ 41 := by
        linarith only [mul_le_mul_of_nonneg_right hf1_r (sq_nonneg (G : ℝ)),sq_nonneg (G : ℝ),
          pow_le_pow_right₀ hG1 (by decide : 4 ≤ 41),
          mul_le_mul_of_nonneg_right hGr (pow_nonneg hG_pos.le 3),
          mul_le_mul_of_nonneg_right hGr (sq_nonneg (G : ℝ))]
      linarith only [hWt, hG3, mul_le_mul_of_nonneg_left hGp (by positivity : (0:ℝ) ≤ ((fillerCount A a_yg + 1 : ℕ) : ℝ)),
        mul_le_mul_of_nonneg_right hGr (pow_nonneg hG_pos.le 41),pow_nonneg hG_pos.le 41]
    exact ⟨hMi, hMc, hWt.trans (by linarith only [mul_le_mul_of_nonneg_right hGr (pow_nonneg hG_pos.le 41), pow_nonneg hG_pos.le 41]), hWs, hGp⟩
  obtain ⟨hMi_le, hMc_le, hWt_le, hWs_le, _⟩ := hG_poly_M
  have hWq_le : ∀ W_x : ℝ, W_x ≤ (G : ℝ) ^ 42 →
      N_parts * (W_x + (Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit))) +
          Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1)) +
        (Real.log (((batch G * batch G : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
          2 * (Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2))) +
            Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1))) + 3 * ellCirc G) ≤ (G : ℝ) ^ 45 := by
    intro W_x hWx
    have hell : ellCirc G ≤ 8 * (G : ℝ) ^ 2 := by
      unfold ellCirc
      linarith only [pow_le_pow_left₀ (_root_.sq_nonneg _) hG_quad 2]
    have hsum : W_x + (Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit))) +
          Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1)) +
        (Real.log (((batch G * batch G : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
          2 * (Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2))) +
            Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1))) + 3 * ellCirc G ≤ (G : ℝ) ^ 44 := by
      linarith only [hWx, hMi_le, hMc_le, hell, pow_le_pow_right₀ hG1 (by decide : 2 ≤ 42),
        mul_le_mul_of_nonneg_right h100G (pow_nonneg hG_pos.le 42), pow_nonneg hG_pos.le 42,
        pow_le_pow_right₀ hG1 (by decide : 43 ≤ 44)]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ N_parts)).trans
      ((mul_le_mul_of_nonneg_right hNpG (pow_nonneg hG_pos.le 44)).trans_eq (by ring))
  have hrate_crushed : ∀ W_x : ℝ, 0 ≤ W_x → W_x ≤ (G : ℝ) ^ 45 →
      N_parts * levelTop (heightCirc G) (Fintype.card (Parts X Z)) * N_bas *
        (2 * W_x + 48) * Real.exp (-(ellCirc G) / 4) / J.mass ≤ 100 * (G : ℝ) ^ (-20 : ℤ) := by
    intro W_x hWx0 hWx
    rw [mul_div_assoc]
    have hlt : levelTop (heightCirc G) (Fintype.card (Parts X Z)) =
        (3 : ℝ) ^ (Fintype.card (Parts X Z)) * ((G : ℝ) ^ 320 * (batch G : ℝ)) := rfl
    rw [hlt]
    have h2W : 2 * W_x + 48 ≤ 10 * (G : ℝ) ^ 60 := by
      linarith only [hWx, pow_le_pow_right₀ hG1 (by decide : 45 ≤ 60),
        pow_le_pow_right₀ hG1 (by decide : 1 ≤ 60), pow_one (G:ℝ), h100G]
    have hb12 : (batch G : ℝ) ≤ (batch G : ℝ) ^ 2 := by nlinarith only [hb1]
    refine (mul_le_mul_of_nonneg_left hexp_div_J (by positivity)).trans ?_
    rw [← mul_assoc _ 100, mul_comm _ 100, mul_assoc 100]
    refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hdec_nparts) (by norm_num)
    have hfac : (G : ℝ) ^ 320 * (batch G : ℝ) * (2 * W_x + 48) ≤ 10 * (G : ℝ) ^ 380 * (batch G : ℝ) ^ 2 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hb12 (by positivity : (0 : ℝ) ≤ (G : ℝ) ^ 320)) h2W
        (by positivity) (by positivity)
      linarith only [this,show (G : ℝ) ^ 320 * (batch G : ℝ) ^ 2 * (10 * (G : ℝ) ^ 60) = 10 * (G : ℝ) ^ 380 * (batch G : ℝ) ^ 2 by ring]
    have hc_nn : 0 ≤ N_parts * (3 : ℝ) ^ (Fintype.card (Parts X Z)) * N_bas := by positivity
    linarith only [mul_le_mul_of_nonneg_left hfac hc_nn]
  have hWq_nn : ∀ W_x : ℝ, 0 ≤ W_x →
      0 ≤ N_parts * (W_x + (Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit))) +
          Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1)) +
        (Real.log (((batch G * batch G : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
          2 * (Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2))) +
            Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1))) + 3 * ellCirc G) := by
    intro W_x hWx0
    have := Real.log_nonneg (le_max_left (1 : ℝ) (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
    have := Real.log_nonneg (le_max_left (1 : ℝ) (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
    have := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (batch G)))
    have := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (batch G * batch G)))
    have := multCost_nonneg' b_std
    have : 0 ≤ ellCirc G := by unfold ellCirc; positivity
    positivity
  have hWt_nn : 0 ≤ Real.log (max 1 (C_b * (max 1 C_kit +
      (G : ℝ) * ((fillerCount A a_yg + 1 : ℕ) : ℝ) * B_arch))) +
      (G : ℝ) * (R_p + meshMaxVol A) + (G : ℝ) ^ 41 +
      (((fillerCount A a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p) := by
    have := Real.log_nonneg (le_max_left (1 : ℝ) (C_b * (max 1 C_kit + (G : ℝ) * ((fillerCount A a_yg + 1 : ℕ) : ℝ) * B_arch)))
    have := meshMaxVol_nonneg A
    positivity
  have hρ_allow :
      N_parts * levelTop (heightCirc G) (Fintype.card (Parts X Z)) * N_bas *
        (2 * (N_parts * ((Real.log (max 1 (C_b * (max 1 C_kit +
          (G : ℝ) * ((fillerCount A a_yg + 1 : ℕ) : ℝ) * B_arch))) +
          (G : ℝ) * (R_p + meshMaxVol A) + (G : ℝ) ^ 41 +
          (((fillerCount A a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p)) +
          (Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit))) +
            Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1)) +
          (Real.log (((batch G * batch G : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
            2 * (Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2))) +
              Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1))) + 3 * ellCirc G)) + 48) *
        Real.exp (-(ellCirc G) / 4) / J.mass ≤ (G : ℝ) ^ (-10 : ℤ) := by
    refine (hrate_crushed _ (hWq_nn _ hWt_nn) (hWq_le _ hWt_le)).trans ?_
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat, ← one_div, ← one_div,
      mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (4 : ℝ) ^ 10 ≤ (G : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hGr 10
    norm_num at h4
    linarith only [mul_le_mul_of_nonneg_right h4 (pow_nonneg hG_pos.le 10),pow_nonneg hG_pos.le 10]
  have hGz_15_10 : (G : ℝ) * (G : ℝ) ^ (-15 : ℤ) ≤ (G : ℝ) ^ (-10 : ℤ) / 4 := by
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat, ← one_div, ← one_div,
      mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (4 : ℝ) ≤ (G : ℝ) ^ 4 := hGr.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ hG1 (by decide)))
    linarith only [mul_le_mul_of_nonneg_right h4 (pow_nonneg hG_pos.le 11)]
  refine ⟨{
    hG_eq := hG_def
    hG4 := hG4
    hm₁ := inferInstance
    hn_kit := inferInstance
    hC₀_pos := hC₀
    hH_req_nn := hH_req
    hε_clean_pos := hε_clean
    ht1 := ht1
    hT_sub := hT_sub
    hT_kit_closed := hT_cl
    hT_dvd := hT_dvd
    hT_kit_sup2 := hT_sup2
    hp_spec := fun j => (hp j).2
    C_alloc := C_alloc
    D_alloc := D_alloc
    hC_alloc_pos := hC_alloc
    hD_alloc_pos := hD_alloc
    C_v := C_v
    hC_v_pos := hC_v_pos
    B := B
    hB_e := rfl
    hB_p := rfl
    hB_top := rfl
    hsize := hsize
    hf₁_le := hf₁_le
    hr' := fun j i' => ⟨fillerWidth_pos A a_yg B.hr_ord B.hT i',
      fillerWidth_le A a_yg B.hr_ord B.hT B.hord B.hincr i'⟩
    h_eps10 := h_eps10
    v_kit := v_kit
    d_kit := d_kit
    C_kit := C_kit
    r_kit := r_kit
    hv_not := hv_not
    hv_e := hv_e
    hv_f := hv_f
    hv_log_lo := hv_lo
    hv_log_hi := hv_hi
    hd_kit_pos := hd_pos
    hd_kit_le := hd_le
    hC_kit_pos := hC_pos
    hC_kit_le := hC_le
    v_kit_lt_p := hv_lt_p
    v_kit_lt_alloc := hv_lt_a
    v_per := v_per
    hv_per_p := hv_per_spec.1
    hv_per_disc := hv_per_spec.2.1
    hv_per_e := hv_per_spec.2.2.1
    hv_per_f := hv_per_spec.2.2.2.1
    K_D := K_D
    hK_D_pos := hKD_pos
    hD₀_req := hD₀_req
    hD₀_pos := hD₀_pos
    hD₀_le := hD₀_le
    hb_min_le := hb_min_le
    hW₀_lo := hW₀_lo
    hW₀_hi := hW₀_hi
    hprefix_dvd := fun i hi q u => by
      have hexp : b_start + i * l_step ≤ denom * b_min := by
        have h1 : b_start + i * l_step ≤ b_min := by
          dsimp [b_min]; have := Nat.mul_le_mul_right l_step hi.le; omega
        exact h1.trans (Nat.le_mul_of_pos_left b_min hden_pos)
      exact support_dvd_varUMod r_kit hT_dvd hexp u
    hprefix_log := fun i hi => by
      rw [Carry.prefix_log]
      have h1 : (b_start : ℝ) + (i : ℝ) * (l_step : ℝ) ≤ (G : ℝ) ^ 39 := by
        have : b_start + i * l_step ≤ b_min := by
          dsimp [b_min]; have := Nat.mul_le_mul_right l_step hi.le; omega
        exact_mod_cast this.trans hb_min_le
      have hlogT_nn : 0 ≤ Real.log (Carry.support T : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Carry.support_pos T)
      exact (mul_le_mul_of_nonneg_right h1 hlogT_nn).trans hpref_40
    hN := hN
    hη_lt := hη_lt
    hpad_z := hpad_z
    R_p := R_p
    hRp_nn := hRp_nn
    hRp_upper := hRp_q.trans (div_le_self hG_pos.le (by norm_num))
    hCall_upper := hCallG
    hR_s := hR_s
    hR_a := hR_a
    htop_Hf := by
      exact (pow_le_pow_right₀ hG1 (by decide : 250 ≤ 320)).trans (le_mul_of_one_le_right (by positivity) hb1)
    htop_em := hdep_300
    hs_open_cond := fun q i => by
      have he := hext_le q i
      have h1 : (G : ℝ) ^ 250 + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * etaCirc G *
          (((G : ℝ) ^ 300 * (batch G : ℝ)) / 2) ≤ 2 * (G : ℝ) ^ 250 := by
        linarith only [hdepth_eta, one_le_pow₀ hG1 (n := 250)]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) he
        (Nat.cast_nonneg _) (by positivity)
      refine h2.trans ?_
      rw [show 2 * (2 * (G : ℝ) ^ 250) * ((G : ℝ) ^ 42 * (batch G : ℝ)) =
          (4 * (G : ℝ) ^ 292) * (batch G : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hGr (pow_nonneg hG_pos.le 292)).trans
        ((show (G : ℝ) * (G : ℝ)^292 = (G : ℝ)^293 by ring).trans_le (pow_le_pow_right₀ hG1 (by decide)))) (by positivity)
    hs_open_Hf := by
      change (G : ℝ)^300 * (batch G : ℝ) + (G : ℝ)^250 +
          (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * etaCirc G * (((G : ℝ)^300 * (batch G : ℝ))/2) +
          (G : ℝ)^300 * (batch G : ℝ)/2 ≤ (G : ℝ)^320 * (batch G : ℝ)
      have a : (G:ℝ)^250 ≤ (G:ℝ)^300 * (batch G:ℝ) := (pow_le_pow_right₀ hG1 (by decide : 250 ≤ 300)).trans
        (le_mul_of_one_le_right (by positivity) hb1)
      have b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG1 (by decide : 301 ≤ 320)) (Nat.cast_nonneg (α:=ℝ) (batch G))
      have c := mul_le_mul_of_nonneg_right hGr (by positivity : 0 ≤ (G:ℝ)^300 * (batch G:ℝ))
      linarith only [a, b, c, one_le_pow₀ hG1 (n := 250), hdepth_eta]
    hδ_open_le := fun q => by
      have hsc_pos : 0 < (batch G : ℝ) * J.mass := mul_pos (zero_lt_one.trans_le hb1) hJ_pos
      -- Term 1: 4 * ∑ cirFallSum
      have hkf : kitFieldCardBound T_kit v_kit ≤ d_E * C_v * Real.log (G : ℝ) + |K_field| :=
        (kitFieldCardBound_le_of_log_v T_kit v_kit hv_f).trans
          (add_le_add (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv_hi hd_E_pos.le) (le_abs_self _))
      have hkf2 : kitFieldCardBound T_kit v_kit ≤ (d_E * C_v + |K_field| + 1) * (G : ℝ) := by
        linarith only [hkf,mul_le_mul_of_nonneg_left (Real.log_le_self hG_pos.le) (mul_nonneg hd_E_pos.le hC_v_pos.le),
          le_mul_of_one_le_right (abs_nonneg K_field) hG1,hG_pos]
      have hplain : (G:ℝ)^400 * (batch G:ℝ)^2 * etaCirc G ≤ (G:ℝ)^(-15:ℤ) := by
        simpa only [etaCirc,neg_one_mul] using hdec_plain
      have hcf_i : ∀ i : Pool.Places T_kit,
          cirFallSum r_kit (a₀_f q) (b₀_f q) i ((G : ℝ) ^ 250) (F₀.D PUnit.unit) ≤
            J.mass * (N_parts * (3 : ℝ) ^ d_dep * (d_E * C_v + |K_field| + 1) *
              ((G : ℝ) ^ 275 * Real.sqrt (batch G : ℝ))) := by
        intro i
        have hc := cirFallSum_constFactory_tight r_kit (a₀_f q) (b₀_f q) i hz_eq (etaCirc G)
          (heightCirc G) (ellCirc G) ((G : ℝ) ^ 250) hN (heightCirc_nonneg G)
          (ellCirc_nonneg G) (by positivity) (by positivity) (hext_le q i)
        exact hc.trans (mul_le_mul_of_nonneg_left (fall_point (d:=(3:ℝ)^d_dep) (n:=N_parts)
          h100G hb1 (etaCirc_pos G).le hplain hkf2 (by positivity) (by positivity) (by positivity)) hJ_pos.le)
      have ht1_le : 4 * (∑ i : Pool.Places T_kit, cirFallSum r_kit (a₀_f q) (b₀_f q) i ((G : ℝ) ^ 250) (F₀.D PUnit.unit)) ≤
          (G : ℝ) ^ (-10 : ℤ) / 4 * ((batch G : ℝ) * J.mass) := by
        have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hcf_i i
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
        exact fall_sum hG1 hb600 hJ_pos.le hs hpool10
      have h15small := (le_mul_of_one_le_left (by positivity : 0 ≤ (G:ℝ)^(-15:ℤ)) hG1).trans hGz_15_10
      -- Term 2: 3 * J.mass * (depth * eta * s_open / 2) * logSize
      have ht2_le : 3 * (J.mass * ((circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * etaCirc G *
            (((G : ℝ) ^ 300 * (batch G : ℝ)) / 2)) *
            r_kit.ctx.logSize (poolKit_fullExtent r_kit (a₀_f q) (b₀_f q))) ≤
          (G : ℝ) ^ (-10 : ℤ) / 4 * ((batch G : ℝ) * J.mass) := by
        rw [multiLeaf_amount_eq_logSize r_kit (a₀_f q) (b₀_f q)]
        have hd_cnst : (d_dep : ℝ) ≤ (3 : ℝ) ^ d_dep := by
          exact_mod_cast Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 3))
        have hkp := (mul_le_mul_of_nonneg_right (hcd_le.trans hd_cnst)
          (pow_nonneg hG_pos.le 250)).trans hdep_300
        exact (fall_depth hG1 hb1 hJ_pos.le (etaCirc_pos G).le hd_E_pos.le hd3G
          (Nat.cast_nonneg _) hkp (hAq_le q) hplain).trans (mul_le_mul_of_nonneg_right h15small hsc_pos.le)
      -- Term 3: 6 * multiLeafFleet.work.err
      have ht3_le : 6 * (multiLeafFleet r_kit F₀ (a₀_f q) (b₀_f q)).work.err ≤
          (G : ℝ) ^ (-10 : ℤ) / 4 * ((batch G : ℝ) * J.mass) := by
        have herr := multiLeafFleet_err_crushed r_kit hC_pos.le (a₀_f q) (b₀_f q) hz_eq (etaCirc G)
          (heightCirc G) (ellCirc G) hN (heightCirc_nonneg G) (ellCirc_nonneg G)
        try dsimp only at herr
        unfold Shadow.rate at herr
        rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_mul] at herr
        have hW0_nn : 0 ≤ Real.log (C_b * max 1 C_kit) := by
          refine Real.log_nonneg ?_
          have hCb1 : 1 ≤ C_b := (exists_basis_arch_const b_std).choose_spec.1
          exact one_le_mul_of_one_le_of_one_le hCb1 (le_max_left _ _)
        have hW0_le : Real.log (C_b * max 1 C_kit) ≤ (G : ℝ) ^ 2 := by
          have hv1 : (1 : ℝ) ≤ (v_kit.resPrime.val : ℝ) := by exact_mod_cast v_kit.resPrime.property.pos
          have hCb_pos : 0 < C_b := zero_lt_one.trans_le (exists_basis_arch_const b_std).choose_spec.1
          have hu : max 1 C_kit ≤ 1 + (v_kit.resPrime.val : ℝ) * C_kit :=
            max_le (le_add_of_nonneg_right (by positivity))
              ((le_mul_of_one_le_left hC_pos.le hv1).trans (le_add_of_nonneg_left zero_le_one))
          have hv := Real.log_le_log (mul_pos hCb_pos (zero_lt_one.trans_le (le_max_left 1 C_kit)))
            ((mul_le_mul_of_nonneg_left hu hCb_pos.le).trans (le_max_right 1 _))
          have hlog_b : 0 ≤ Real.log ((batch G:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
          linarith only [hv,hMi_le,hlog_b,multCost_nonneg' b_std]
        have hWtot_le : N_parts * (Real.log (C_b * max 1 C_kit) +
              (Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit))) +
                Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1))) +
            Pool.amount v_kit T_kit (batch G) (denom * d_kit) (denom * a₀_f q) (denom * b₀_f q) +
            N_parts * ((Real.log (((batch G * batch G : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
              2 * (Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2))) +
                Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1))) + 3 * ellCirc G) ≤ (G : ℝ) ^ 45 := by
          have hell : ellCirc G ≤ 8 * (G : ℝ) ^ 2 := by
            unfold ellCirc
            linarith only [pow_le_pow_left₀ (_root_.sq_nonneg _) hG_quad 2]
          have hn : 0 ≤ N_parts := Nat.cast_nonneg _
          linarith only [mul_le_mul_of_nonneg_left hW0_le hn,mul_le_mul_of_nonneg_left hMi_le hn,
            mul_le_mul_of_nonneg_left hMc_le hn,mul_le_mul_of_nonneg_left hell hn,hAq_le q,
            mul_le_mul_of_nonneg_right hNpG (_root_.sq_nonneg (G:ℝ)),pow_le_pow_right₀ hG1 (by decide : 3 ≤ 41),
            mul_le_mul_of_nonneg_right h100G (pow_nonneg hG_pos.le 41),pow_nonneg hG_pos.le 41,
            pow_le_pow_right₀ hG1 (by decide : 42 ≤ 45)]
        have hWtot_nn : 0 ≤ N_parts * (Real.log (C_b * max 1 C_kit) +
              (Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit))) +
                Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1))) +
            Pool.amount v_kit T_kit (batch G) (denom * d_kit) (denom * a₀_f q) (denom * b₀_f q) +
            N_parts * ((Real.log (((batch G * batch G : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
              2 * (Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2))) +
                Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1))) + 3 * ellCirc G) := by
          have ha := amount_nonneg' v_kit T_kit (batch G) (denom * d_kit) (denom * a₀_f q) (denom * b₀_f q)
          linarith only [ha,hWq_nn _ hW0_nn]
        have hrc := (div_le_iff₀ hJ_pos).mp (hrate_crushed _ hWtot_nn hWtot_le)
        have aux : ∀ a n H b m W z j y t : ℝ,
            a ≤ n*(H*(b*m)*(2*W+48)*z) →
            n*H*m*(2*W+48)*z ≤ 100*y*j →
            600*y ≤ t/4 → 0 ≤ b → 0 ≤ b*j →
            6*a ≤ t/4*(b*j) := by
          intro a n H b m W z j y t ha hc hy hb hj
          linarith only [ha,mul_le_mul_of_nonneg_left hc hb,mul_le_mul_of_nonneg_right hy hj]
        exact aux _ N_parts _ _ N_bas _ _ J.mass _ _ herr hrc (quote_rate h100G).2 (Nat.cast_nonneg _) hsc_pos.le
      -- Term 4: ε_aux
      have ht4_le : (G : ℝ) ^ (-15 : ℤ) * ((batch G : ℝ) * J.mass) ≤
          (G : ℝ) ^ (-10 : ℤ) / 4 * ((batch G : ℝ) * J.mass) :=
        mul_le_mul_of_nonneg_right h15small hsc_pos.le
      linarith only [ht1_le, ht2_le, ht3_le, ht4_le]
    hρ_allow := hρ_allow
    hϵ_quote := by
      have hGp_nn : 0 ≤ Real.log (max 1 C_b) + R_p + max 0 C_alloc + Shadow.multCost b_std + Real.log 2 :=
        add_nonneg (add_nonneg (add_nonneg (add_nonneg (Real.log_nonneg (le_max_left _ _))
          hRp_nn) (le_max_left _ _)) (multCost_nonneg' b_std)) (Real.log_nonneg (by norm_num))
      have hWs_nn := add_nonneg hWt_nn (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (fillerCount A a_yg + 1)) hGp_nn)
      have hrc := hrate_crushed _ (hWq_nn _ hWs_nn) (hWq_le _ hWs_le)
      have hf1_r : ((fillerCount A a_yg + 1 : ℕ) : ℝ) ≤ 2 * (G : ℝ) := by
        have h : ((fillerCount A a_yg + 1 : ℕ) : ℝ) ≤ (G : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hf₁_le
        linarith only [h,hG1]
      have hv : 0 ≤ 4 * C_b1 * max 1 B_arch * (Carry.support T_kit : ℝ) ^ 2 := by
        have : 1 ≤ C_b1 := le_max_left _ _
        positivity
      have hs : 0 ≤ Real.log (max 1 C_b1) := Real.log_nonneg (le_max_left _ _)
      have hr : 0 ≤ N_parts + N_bas := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have htag : ((Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) * Fintype.card A.m.s + 3) * 3 : ℝ) +
          d_E + |Output.archLoss b_std| ≤ (G : ℝ) := by
        linarith only [hdec_misc, hv, hs, hr, hC_v_pos, le_max_left 0 C_alloc, multCost_nonneg' b_std]
      have ht0 : (0:ℝ) ≤ (Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) * Fintype.card A.m.s + 3) * 3 := by positivity
      have htk := quote_tag (c := Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) * Fintype.card A.m.s)
        h100G hf₁_le (by push_cast; linarith only [htag,hd_E_pos,abs_nonneg (Output.archLoss b_std)])
      have hk0 : 0 ≤ K_step := by dsimp only [K_step]; positivity
      exact quote_total h100G (Nat.cast_nonneg _) hf1_r hrc (eps_pos G).le hk0 hdec_eps
        hGz_15_10 (Nat.cast_nonneg _) htk (quote_mult h100G
          (hRp_q.trans (div_le_self hG_pos.le (by norm_num))) hWs_le
          (by linarith only [htag,ht0,hd_E_pos,le_abs_self (Output.archLoss b_std)] :
            Output.archLoss b_std ≤ (G:ℝ))
          hd_E_pos.le (by linarith only [htag,ht0,abs_nonneg (Output.archLoss b_std)]))
    hsmall_exp := fun τ_e => by
      try dsimp only
      have hw := multiLeafFactory_width_le r_kit hC_pos.le hz_eq (etaCirc G) (heightCirc G) (ellCirc G)
        hN (heightCirc_nonneg G) (ellCirc_nonneg G) 0 PUnit.unit
      try dsimp only at hw
      have hlog_τ : Real.log (2 * max 1 (basisSum E τ_e)) ≤ Real.log (2 * max 1 B_arch) :=
        Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
          (max_le_max le_rfl (basisSum_le_basisSumSup τ_e)) zero_le_two)
      have hlog_mat : Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit))) ≤
          Real.log (2 * C_b1) + (6 + C_v) * Real.log (G : ℝ) := hW_mat_le
      have hlog_2Cb : Real.log (2 * C_b1) ≤ Real.log (max 1 (C_b1 * max 1 (B_arch * (Carry.support T_kit : ℝ) ^ 2))) + Real.log 2 := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        have h1 : C_b1 ≤ max 1 (C_b1 * max 1 (B_arch * (Carry.support T_kit : ℝ) ^ 2)) :=
          (le_mul_of_one_le_right (by positivity) (le_max_left _ _)).trans (le_max_right _ _)
        linarith only [Real.log_le_log (by positivity) h1]
      have hlog2_1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
      have hf1_log' : ((fillerCount A a_yg + 1 : ℕ) : ℝ) ≤ (L_fil + 1) * (Real.log (G : ℝ)) ^ 4 := by
        push_cast; linarith only [hf₁_log,one_le_pow₀ hlog1 (n := 4)]
      have hRp_log : R_p ≤ ((k₁ : ℝ) + 1 + meshMaxVol A) * (Real.log (G : ℝ)) ^ 8 := by
        dsimp only [R_p]; linarith only [one_le_pow₀ hlog1 (n := 8),le_mul_of_one_le_right (meshMaxVol_nonneg A) (one_le_pow₀ hlog1 (n:=8))]
      have hE_log : Real.log (coordArchConst E * (max 1 C_kit + (G : ℝ) *
            (((fillerCount A a_yg + 1 : ℕ) : ℝ) *
              (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A a_yg + 1) *
              (Real.exp R_p * B_arch)))) ≤
          Real.log (coordArchConst E) + Real.log (max 1 B_arch) + 1 +
            (8 + (L_fil + 2) * ((k₁ : ℝ) + 2 + meshMaxVol A + max 0 C_alloc)) * (Real.log (G : ℝ)) ^ 12 := by
        have hC_ge := one_le_coordArchConst E
        have hexp_ge : (1 : ℝ) ≤ Real.exp (R_p + max 0 C_alloc) := Real.one_le_exp (by positivity)
        have harg : max 1 C_kit + (G : ℝ) * (((fillerCount A a_yg + 1 : ℕ) : ℝ) *
              (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A a_yg + 1) * (Real.exp R_p * B_arch)) ≤
            2 * (G : ℝ) ^ 6 * ((fillerCount A a_yg + 1 : ℕ) : ℝ) *
              (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A a_yg + 1) * (Real.exp R_p * max 1 B_arch) := by
          have hck : max 1 C_kit ≤ (G : ℝ) ^ 6 := max_le (one_le_pow₀ hG1) hC_le
          have hbig : 1 ≤ ((fillerCount A a_yg + 1 : ℕ) : ℝ) *
              (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A a_yg + 1) * (Real.exp R_p * max 1 B_arch) :=
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos _) (one_le_pow₀ hexp_ge))
              (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hRp_nn) (le_max_left _ _))
          have hG16 : (G : ℝ) ≤ (G : ℝ) ^ 6 := (pow_one _).symm.trans_le (pow_le_pow_right₀ hG1 (by decide))
          have h2 : (G : ℝ) * (((fillerCount A a_yg + 1 : ℕ) : ℝ) *
              (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A a_yg + 1) * (Real.exp R_p * B_arch)) ≤
              (G : ℝ) ^ 6 * (((fillerCount A a_yg + 1 : ℕ) : ℝ) *
              (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A a_yg + 1) * (Real.exp R_p * max 1 B_arch)) := by
            have := basisSumSup_nonneg E
            have hba : Real.exp R_p * B_arch ≤ Real.exp R_p * max 1 B_arch :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
            exact mul_le_mul hG16 (mul_le_mul_of_nonneg_left hba (by positivity)) (by positivity) (by positivity)
          linarith only [hck,h2,mul_le_mul_of_nonneg_left hbig (pow_nonneg hG_pos.le 6)]
        have hba0 : 0 ≤ B_arch := basisSumSup_nonneg E
        have hck0 : 0 < max 1 C_kit := zero_lt_one.trans_le (le_max_left _ _)
        have hfc0 : (0:ℝ) < ((fillerCount A a_yg + 1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        refine (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left harg (by positivity))).trans ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (pow_ne_zero _ (Real.exp_pos _).ne'),
          Real.log_mul (by positivity) hfc0.ne',
          Real.log_mul (by norm_num) (pow_ne_zero _ hG_pos.ne'),
          Real.log_mul (Real.exp_pos _).ne' (by positivity),
          Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp]
        have hlf1 : Real.log ((fillerCount A a_yg + 1 : ℕ) : ℝ) ≤ 2 * Real.log (G : ℝ) := by
          have : ((fillerCount A a_yg + 1 : ℕ) : ℝ) ≤ (G : ℝ) ^ 2 := by
            exact_mod_cast (Nat.succ_le_succ hf₁_le).trans (by nlinarith only [hG4])
          exact (Real.log_le_log (by positivity) this).trans (by rw [Real.log_pow]; norm_num)
        have hl_p : Real.log (G : ℝ) ≤ (Real.log (G : ℝ)) ^ 12 :=
          (pow_one _).symm.trans_le (pow_le_pow_right₀ hlog1 (by decide))
        have h1_p : 1 ≤ (Real.log (G : ℝ)) ^ 12 := one_le_pow₀ hlog1
        have h1_8 : 1 ≤ (Real.log (G : ℝ)) ^ 8 := one_le_pow₀ hlog1
        have hprod_f : ((fillerCount A a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p ≤
            (L_fil + 2) * ((k₁ : ℝ) + 2 + meshMaxVol A + max 0 C_alloc) * (Real.log (G : ℝ)) ^ 12 := by
          have hr1 : R_p + max 0 C_alloc ≤ ((k₁ : ℝ) + 2 + meshMaxVol A + max 0 C_alloc) * (Real.log (G : ℝ)) ^ 8 := by
            linarith only [hRp_log, h1_8, le_mul_of_one_le_right (le_max_left 0 C_alloc) h1_8]
          have hr2 : R_p ≤ 1 * (((k₁ : ℝ) + 2 + meshMaxVol A + max 0 C_alloc) * (Real.log (G : ℝ)) ^ 12) := by
            have := pow_le_pow_right₀ hlog1 (by decide : 8 ≤ 12)
            rw [one_mul]
            exact (le_add_of_nonneg_right (le_max_left 0 C_alloc)).trans (hr1.trans
              (mul_le_mul_of_nonneg_left this (by have := meshMaxVol_nonneg A; positivity)))
          have hm := mul_le_mul hf1_log' hr1 (by positivity) (by positivity)
          have hpow : (Real.log (G : ℝ)) ^ 4 * (Real.log (G : ℝ)) ^ 8 = (Real.log (G : ℝ)) ^ 12 := by ring
          linarith only [hm,hr2]
        norm_num at hprod_f hlf1 ⊢; linarith only [hprod_f,hl_p,hlf1,hlog2_1]
      have h1_12 : 1 ≤ (Real.log (G : ℝ)) ^ 12 := one_le_pow₀ hlog1
      have h1_4 : (Real.log (G : ℝ)) ^ 4 ≤ (Real.log (G : ℝ)) ^ 12 := pow_le_pow_right₀ hlog1 (by decide)
      have h1_2 : (Real.log (G : ℝ)) ^ 2 ≤ (Real.log (G : ℝ)) ^ 12 := pow_le_pow_right₀ hlog1 (by decide)
      have h1_1 : Real.log (G : ℝ) ≤ (Real.log (G : ℝ)) ^ 12 := (pow_one _).symm.trans_le (pow_le_pow_right₀ hlog1 (by decide))
      have hw_le : (F_impl.D PUnit.unit).width F_impl.b (fun _ => 0) F_impl.ℓ ≤
          N_parts * (4 * Shadow.multCost b_std +
            3 * Real.log (max 1 (C_b1 * max 1 (B_arch * (Carry.support T_kit : ℝ) ^ 2))) + 100 +
            (148 + 3 * C_v) * (Real.log (G : ℝ)) ^ 4) := by
        refine hw.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        unfold ellCirc
        have hl14 : Real.log (G : ℝ) ≤ (Real.log (G : ℝ)) ^ 4 := (pow_one _).symm.trans_le (pow_le_pow_right₀ hlog1 (by decide))
        have hl24 : (Real.log (G : ℝ)) ^ 2 ≤ (Real.log (G : ℝ)) ^ 4 := pow_le_pow_right₀ hlog1 (by decide)
        linarith only [hlog_mat, hlog_2Cb, hW_δ_le, hlogb, hlogb2, hlog2_1,
          hCv2,hl14,hl24,_root_.sq_nonneg (Real.log (G:ℝ)),mul_nonneg hC_v_pos.le (pow_nonneg (zero_le_one.trans hlog1) 4)]
      have h3Cv : (148 + 3 * C_v) * (Real.log (G : ℝ)) ^ 4 ≤ 1 * (Real.log (G : ℝ)) ^ 12 := by
        have h1 : 3 * C_v * (Real.log (G : ℝ)) ^ 4 = 3 * (C_v * Real.log (G : ℝ)) * (Real.log (G : ℝ)) ^ 3 := by ring
        have h2 : 3 * (C_v * Real.log (G : ℝ)) * (Real.log (G : ℝ)) ^ 3 ≤ 12 * (Real.log (G : ℝ)) ^ 5 := by
          linarith only [mul_le_mul_of_nonneg_right hCv2 (pow_nonneg (zero_le_one.trans hlog1) 3)]
        have h3 : 148 * (Real.log (G : ℝ)) ^ 4 + 12 * (Real.log (G : ℝ)) ^ 5 ≤ 160 * (Real.log (G : ℝ)) ^ 5 := by
          linarith only [pow_le_pow_right₀ hlog1 (by decide : 4 ≤ 5)]
        have h4 : 160 * (Real.log (G : ℝ)) ^ 5 ≤ (Real.log (G : ℝ)) ^ 12 := by
          have : (Real.log (G : ℝ)) ^ 12 = (Real.log (G : ℝ)) ^ 7 * (Real.log (G : ℝ)) ^ 5 := by ring
          have hl : (160 : ℝ) ≤ (Real.log (G : ℝ)) ^ 7 := by
            have := pow_le_pow_left₀ (by norm_num) hlog10 7; norm_num at this; linarith only [this]
          linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg (zero_le_one.trans hlog1) 5)]
        linarith only [h1,h2,h3,h4]
      refine (add_le_add (add_le_add hlog_τ (mul_le_mul_of_nonneg_left hE_log (by positivity))) hw_le).trans ?_
      refine le_trans ?_ hdec_arch
      have hKa : Real.log (2 * max 1 B_arch) +
          N_parts * (Real.log (coordArchConst E) + Real.log (max 1 B_arch) + 1) +
          N_parts * (4 * Shadow.multCost b_std +
            3 * Real.log (max 1 (C_b1 * max 1 (B_arch * (Carry.support T_kit : ℝ) ^ 2))) + 100) ≤ K_arch :=
        le_max_right _ _
      have hKa_nn : 0 ≤ K_arch := zero_le_one.trans (le_max_left _ _)
      have hn : 0 ≤ N_parts := Nat.cast_nonneg _
      linarith only [hKa, le_mul_of_one_le_right hKa_nn (one_le_pow₀ hlog1 (n:=12)),
        mul_le_mul_of_nonneg_left h3Cv hn,mul_nonneg hn (pow_nonneg (zero_le_one.trans hlog1) 12),
        mul_nonneg (mul_nonneg hn hC_v_pos.le) (pow_nonneg (zero_le_one.trans hlog1) 12)]
    hD_sw_room := fun i hi => by
      try dsimp only
      let B_s := Real.exp (3 * (2 * (G : ℝ)) ^ 3)
      have hBs1 : 1 ≤ B_s := Real.one_le_exp (by positivity)
      have hD_pos : 0 < Real.exp (-D₀_r) / (invCap E r₄ B_s * (r₄ : ℝ)) :=
        div_pos (Real.exp_pos _) (mul_pos (invCap_pos E r₄ hBs1) hr₄_pos)
      have hnc_pos : 0 < Half.noiseCap v_per N_menu := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hk_pos : 0 < (Carry.prefixPower T b_start l_step i : ℝ) :=
        by exact_mod_cast (hρ_orbit (b_start + i * l_step)).2.2
      rw [← Real.log_le_log_iff (mul_pos hnc_pos hk_pos) (mul_pos (Real.exp_pos _) (pow_pos hD_pos G)),
        Real.log_mul hnc_pos.ne' hk_pos.ne', Real.log_mul (Real.exp_pos _).ne' (pow_pos hD_pos G).ne',
        Real.log_exp, Real.log_pow, Real.log_div (Real.exp_pos _).ne' (mul_pos (invCap_pos E r₄ hBs1) hr₄_pos).ne', Real.log_exp,
        Real.log_mul (invCap_pos E r₄ hBs1).ne' hr₄_pos.ne']
      have hinv := invCap_log_le E r₄ hBs1
      dsimp only [B_s] at hinv
      rw [Real.log_exp] at hinv
      have hlog_nc : Real.log (Half.noiseCap v_per N_menu) ≤
          Real.log (max 1 (ModO.repConstant b_std)) + ((N_menu + 1 : ℕ) : ℝ) * ((G : ℝ) ^ 6 + 1) := by
        unfold Half.noiseCap
        have h1 : max 1 (ModO.repConstant b_std * (v_per.resPrime.val : ℝ) ^ (N_menu + 1)) ≤
            max 1 (ModO.repConstant b_std) * (v_per.resPrime.val : ℝ) ^ (N_menu + 1) :=
          max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
            (one_le_pow₀ (by exact_mod_cast v_per.resPrime.property.pos)))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        refine (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) h1).trans ?_
        rw [Real.log_mul (by positivity) (pow_ne_zero _ (by exact_mod_cast v_per.resPrime.property.ne_zero)),
          Real.log_pow]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv_per_log.2.le (Nat.cast_nonneg _))
      have hlog_k : Real.log (Carry.prefixPower T b_start l_step i : ℝ) ≤ ((denom : ℝ) * (b_min : ℝ)) * K_sup := by
        rw [Carry.prefix_log]
        have he : b_start + i * l_step ≤ denom * b_min := by
          have : b_start + i * l_step ≤ b_min := by dsimp [b_min]; have := Nat.mul_le_mul_right l_step hi.le; omega
          exact this.trans (Nat.le_mul_of_pos_left b_min hden_pos)
        have hs : Real.log (Carry.support T : ℝ) ≤ K_sup :=
          Real.log_le_log (by exact_mod_cast Carry.support_pos T)
            (by exact_mod_cast Nat.le_of_dvd (Carry.support_pos T_kit) hT_dvd)
        have hln : 0 ≤ Real.log (Carry.support T : ℝ) := Real.log_nonneg (by exact_mod_cast Carry.support_pos T)
        exact mul_le_mul (by exact_mod_cast he) hs hln (by positivity)
      have hGD : (G : ℝ) * D₀_r = ((G : ℝ) * (K_D : ℝ)) * step_v := by dsimp [D₀_r]; ring
      have hW_lb : (G : ℝ) ^ 40 + (G : ℝ) * D₀_r + ((denom : ℝ) * (b_min : ℝ)) * K_sup ≤ W_0 := by
        dsimp only [W_0]; rw [Nat.cast_pow G 40]
        linarith only [hGD,huw_nn,hstep_lo,mul_le_mul_of_nonneg_left hstep_lo.le (pow_nonneg hG_pos.le 40),
          pow_nonneg hG_pos.le 40]
      linarith only [hdec_room,hlog_nc,hlog_k,hW_lb,mul_le_mul_of_nonneg_left hinv hG_pos.le,hG_pos]
    hprice_aux := by
      try dsimp only
      let B_s := Real.exp (3 * (2 * (G : ℝ)) ^ 3)
      have hBs1 : 1 ≤ B_s := Real.one_le_exp (by positivity)
      have hinv := invCap_log_le E r₄ hBs1
      dsimp only [B_s] at hinv
      rw [Real.log_exp] at hinv
      have hinv_nn : 0 ≤ Real.log (invCap E r₄ B_s) := by
        refine Real.log_nonneg ?_; unfold invCap Reverse.ceilingDet
        exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) (one_le_pow₀ hBs1))
      have hlr4_nn : 0 ≤ Real.log (r₄ : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos r₄)
      have hD_abs : |Real.log (Real.exp (-D₀_r) / (invCap E r₄ B_s * (r₄ : ℝ)))| ≤
          (G : ℝ) + d_E * (Real.log (Nat.factorial r₄ : ℝ) + (r₄ : ℝ) * (3 * (2 * (G : ℝ)) ^ 3)) +
            Real.log (r₄ : ℝ) + 1 := by
        have hinv_p := invCap_pos E r₄ hBs1
        rw [Real.log_div (Real.exp_pos _).ne' (mul_pos (invCap_pos E r₄ hBs1) hr₄_pos).ne', Real.log_exp,
          Real.log_mul (invCap_pos E r₄ hBs1).ne' hr₄_pos.ne', abs_of_nonpos (by linarith only [hD₀_pos,hinv_nn,hlr4_nn])]
        linarith only [hinv,hD₀_le]
      have hRpG : R_p ≤ (G : ℝ) := hRp_q.trans (div_le_self hG_pos.le (by norm_num))
      refine le_trans ?_ hdec_pr
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hG_pos.le)
      have hM : (N_menu : ℝ) * (((G ^ 2 : ℕ) : ℝ) * N_gal * meshMaxVol A + N_parts * N_gal * R_p) ≤
          (N_menu : ℝ) * ((G : ℝ) ^ 2 * N_gal * meshMaxVol A + N_parts * N_gal * (G : ℝ)) := by
        push_cast; gcongr
      have hfr_le : d_E * |Real.log (Real.exp (-D₀_r) / (invCap E r₄ B_s * (r₄ : ℝ)))| +
          (r₄ : ℝ) * ((N_menu : ℝ) * (((G ^ 2 : ℕ) : ℝ) * N_gal * meshMaxVol A + N_parts * N_gal * R_p)) ≤
          d_E * ((G : ℝ) + d_E * (Real.log (Nat.factorial r₄ : ℝ) + (r₄ : ℝ) * (3 * (2 * (G : ℝ)) ^ 3)) +
            Real.log (r₄ : ℝ) + 1) + (r₄ : ℝ) * ((N_menu : ℝ) * ((G : ℝ) ^ 2 * N_gal * meshMaxVol A + N_parts * N_gal * (G : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left hD_abs hd_E_pos.le) (mul_le_mul_of_nonneg_left hM hr₄_pos.le)
      have hfr_nn : 0 ≤ d_E * |Real.log (Real.exp (-D₀_r) / (invCap E r₄ B_s * (r₄ : ℝ)))| +
          (r₄ : ℝ) * ((N_menu : ℝ) * (((G ^ 2 : ℕ) : ℝ) * N_gal * meshMaxVol A + N_parts * N_gal * R_p)) := by
        have := meshMaxVol_nonneg A; positivity
      have hD_term : (r₄ : ℝ) * d_E * D₀_r ≤ (r₄ : ℝ) * d_E * (G : ℝ) := by gcongr
      linarith only [hD_term, hfr_le, hfr_nn, mul_le_mul_of_nonneg_left hfr_le hr₄_pos.le,
        mul_nonneg hr₄_pos.le hfr_nn]
    hH_sel_bound := (scale_powers hgr hG_r_eq hHs_pos.le h2Hs).1
    hcap_GH := (scale_powers hgr hG_r_eq hHs_pos.le h2Hs).2.1
    hcap_g6 := (scale_powers hgr hG_r_eq hHs_pos.le h2Hs).2.2.1
    hD_lvl_half := (scale_powers hgr hG_r_eq hHs_pos.le h2Hs).2.2.2.1
    ht_top_mid := (scale_powers hgr hG_r_eq hHs_pos.le h2Hs).2.2.2.2
    hgap_main := by
      have hM : (G : ℝ) ^ 42 ≤ ((g : ℝ) ^ 4) ^ 84 := by rw [hG_r_eq, ← pow_mul, ← pow_mul]
      have hRM : overhead E + (Real.log (G : ℝ)) ^ 13 ≤ (G : ℝ) ^ 42 :=
        hov_g.trans (by rw [hG_r_eq, ← pow_mul]; exact le_self_pow₀ (by linarith only [hgr]) (by decide))
      have he := scale_error hgr hG_r_eq (zpow_le_one_of_nonpos₀ hG1 (by decide : (-5 : ℤ) ≤ 0))
      exact hevgap ((G : ℝ) ^ 42) (overhead E + (Real.log (G : ℝ)) ^ 13) 0 _
        (by positivity) hM hRM hov_g (by positivity) he
    hrem_sub := by
      have hM : (G : ℝ) ^ 42 ≤ ((g : ℝ) ^ 4) ^ 84 := by rw [hG_r_eq, ← pow_mul, ← pow_mul]
      have hRM : overhead E + (Real.log (G : ℝ)) ^ 13 ≤ (G : ℝ) ^ 42 :=
        hov_g.trans (by rw [hG_r_eq, ← pow_mul]; exact le_self_pow₀ (by linarith only [hgr]) (by decide))
      have he := scale_error hgr hG_r_eq (zpow_le_one_of_nonpos₀ hG1 (by decide : (-10 : ℤ) ≤ 0))
      exact hgrow ((G : ℝ) ^ 42) (overhead E + (Real.log (G : ℝ)) ^ 13) 0 _
        (by positivity) hM hRM hov_g (by positivity) he
    hsecant_sub := scale_secant hgr hG_r_eq hξ_pos hsec_g
    hres_rem := by
      dsimp only
      rw [hG_r_eq, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hrk_g (by positivity : 0 ≤ (g : ℝ)^7)).trans_eq (by ring)
    ha_wide := ha_wide
    hv_per_big := hv_per_big
    ρ := ρ
    hρ_range := hρ_range
    hρ_noise := hρ_noise
    hρ_orbit := hρ_orbit
    hbase_sq := fun j => by
      have := Finset.single_le_sum (f := fun j' => |(Erdos137.Price.packet hζ 1 t (V j')).B / d_E|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      exact this.trans hKbase
    hhe := by
      try dsimp only
      rw [Nat.cast_pow]
      exact scale_price hgr hG_r_eq hHs_pos.le hr₂_pos.le hξ_pos hov_g hhe_g
    hhsmall_eps := scale_end hG1 hξ_pos hr4_xi
  }⟩
end
end Erdos137.FinalPlan

#print axioms Erdos137.FinalPlan.joint_polar_setup
