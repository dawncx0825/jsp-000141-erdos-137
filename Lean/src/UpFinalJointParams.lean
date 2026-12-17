import UpFinalJointCore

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


/-! ## Section 4: `JointSetup` and `joint_polar_setup` -/

/-- Exact pre-grid setup at one scale `G = g ^ 8` and prime tuple `p`, bundling `GridAllocBase`,
`Pool.Kit`, exact zero-rounding `(a₀, b₀, D₀_res, W_0)` calibration, `Half.select_orbit` data,
and every asymptotic bound required by `joint_polar_selection` and `UpFinalPlanSheet`. -/
structure JointSetup {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
    [DecidableEq J_sym] [IsGalois ℚ E] {X Z M n_coord : ℕ} [NeZero M]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    (A : Arrangement hζ V U fee D_leaf)
    (e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym))
    (z_pow : ℕ) (hz_eq : Z + 1 = 2 ^ z_pow)
    [NeZero (rkCard J_sym n_coord)]
    (T T_kit : Finset (FinPlace E))
    (C₀ H_req D₀_req ε_clean : ℝ)
    (b_start l_step a_step G g τ : ℕ)
    (p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes) where
  hG_eq : G = g ^ 8
  hG4 : 4 ≤ G
  hm₁ : NeZero (G ^ 2)
  hn_kit : NeZero (batch G)
  hC₀_pos : 0 < C₀
  hH_req_nn : 0 ≤ H_req
  hε_clean_pos : 0 < ε_clean
  ht1 : 1 < t
  hT_sub : T ⊆ T_kit
  hT_kit_closed : Carry.Closed T_kit
  hT_dvd : Carry.support T ∣ Carry.support T_kit
  hT_kit_sup2 : 2 ≤ Carry.support T_kit
  hp_spec : ∀ j : Option (Fin (Fintype.card J_sym + 1)),
    Eligible E C₀ (p j) ∧
    periodTarget G j < Real.log (p j).val ∧
    Real.log (p j).val < periodTarget G j + 1 ∧
    Carry.support T < (p j).val
  C_alloc : ℝ
  D_alloc : ℕ
  hC_alloc_pos : 0 < C_alloc
  hD_alloc_pos : 0 < D_alloc
  C_v : ℝ
  hC_v_pos : 0 < C_v
  B : GridAllocBase A n_coord G (G ^ 2) (batch G) C_alloc C₀ D_alloc T_kit
  hB_e : B.e_rk = e_rk
  hB_p : B.p = p
  hB_top : B.t_top = (G : ℝ) ^ 300
  hsize : G * (G ^ 2 + fillerCount A B.a_yg) ≤ G ^ 4
  hf₁_le : fillerCount A B.a_yg ≤ G
  hr' : ∀ (j : Fin G) (i' : Fin (fillerCount A B.a_yg)),
    0 < B.fillWidth j i' ∧ B.fillWidth j i' ≤ (G : ℝ) / 2
  h_eps10 : (eps G) ^ 2 ≤ eps G / 10
  v_kit : FinPlace E
  d_kit : ℕ
  C_kit : ℝ
  r_kit : Pool.Kit T_kit v_kit (Bool × Cell X) Z (batch G) d_kit C_kit ((G : ℝ) ^ (-2 : ℤ))
  hv_not : v_kit ∉ T_kit
  hv_e : v_kit.e = 1
  hv_f : v_kit.f = 1
  hv_log_lo : 2 < Real.log (v_kit.resPrime.val : ℝ)
  hv_log_hi : Real.log (v_kit.resPrime.val : ℝ) ≤ C_v * Real.log (G : ℝ)
  hd_kit_pos : 0 < d_kit
  hd_kit_le : Pool.denom (Bool × Cell X) Z * d_kit ≤ batch G
  hC_kit_pos : 0 < C_kit
  hC_kit_le : C_kit ≤ (G : ℝ) ^ 6
  v_kit_lt_p : ∀ j, v_kit.resPrime.val < (p j).val
  v_kit_lt_alloc : ∀ (y : Parts X Z) (g_a : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
    (i : Fin ((B.a_yg y g_a).n j)), v_kit.resPrime.val < ((B.a_yg y g_a).p j i).val
  v_per : FinPlace E
  hv_per_p : v_per.resPrime = p none
  hv_per_disc : v_per.abv (discr E) = 1
  hv_per_e : v_per.e = 1
  hv_per_f : v_per.f = 1
  K_D : ℕ
  hK_D_pos : 0 < K_D
  hD₀_req : D₀_req ≤ (K_D : ℝ) * ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ))
  hD₀_pos : 0 < (K_D : ℝ) * ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ))
  hD₀_le : (K_D : ℝ) * ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ)) ≤ (G : ℝ)
  hb_min_le : b_start + (τ + 1 + a_step) * l_step + 1 ≤ G ^ 39
  hW₀_lo : (G : ℝ) ^ 40 ≤
    (1 + ((G ^ 40 : ℕ) : ℝ) + (G : ℝ) * (K_D : ℝ)) *
      ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ)) +
    ((Pool.denom (Bool × Cell X) Z : ℝ) * ((b_start + (τ + 1 + a_step) * l_step + 1 : ℕ) : ℝ)) *
      Real.log (Carry.support T_kit : ℝ) +
    Shear.unitWidth (batch G) (Pool.denom (Bool × Cell X) Z * d_kit) v_kit.resPrime.val
  hW₀_hi :
    (1 + ((G ^ 40 : ℕ) : ℝ) + (G : ℝ) * (K_D : ℝ)) *
      ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ)) +
    ((Pool.denom (Bool × Cell X) Z : ℝ) * ((b_start + (τ + 1 + a_step) * l_step + 1 : ℕ) : ℝ)) *
      Real.log (Carry.support T_kit : ℝ) +
    Shear.unitWidth (batch G) (Pool.denom (Bool × Cell X) Z * d_kit) v_kit.resPrime.val ≤
    (G : ℝ) ^ 41
  hprefix_dvd : ∀ i < τ + 1 + a_step,
    let D₀_r := (K_D : ℝ) * ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ))
    let a₀_f := coordA (Pool.denom (Bool × Cell X) Z) v_kit.resPrime.val D₀_r
      (((G ^ 40 : ℕ) : ℝ) * ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ)))
      (fun _ => discount (rkCard J_sym n_coord) D₀_r)
    let b₀_f := coordB (G := G) (r₄ := r₄Card J_sym n_coord) (b_start + (τ + 1 + a_step) * l_step + 1)
    ∀ (q : Fin G → Fin (r₄Card J_sym n_coord)) (u : Fin (batch G)),
      Carry.prefixPower T b_start l_step i ∣ varUMod r_kit a₀_f b₀_f q u
  hprefix_log : ∀ i < τ + 1 + a_step,
    Real.log (Carry.prefixPower T b_start l_step i : ℝ) ≤ (G : ℝ) ^ 40
  hN : Narrow (etaCirc G) (maxDepth (Bool × Cell X) Z z_pow)
  hη_lt : etaCirc G < 1
  hpad_z : (Calendar.pad G).z ≤ (1 - etaCirc G) ^ partsDepthBound X Z
  R_p : ℝ
  hRp_nn : 0 ≤ R_p
  hRp_upper : R_p ≤ (G:ℝ)
  hCall_upper : C_alloc ≤ (G:ℝ)
  hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p
  hR_a : ∀ (y : Parts X Z) (g_a : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
    (i : Fin ((B.a_yg y g_a).n j)), Real.log (((B.a_yg y g_a).p j i).val : ℝ) ≤ R_p
  htop_Hf : (G : ℝ) ^ 250 ≤ heightCirc G
  htop_em : levelTop ((G : ℝ) ^ 250) (partsDepthBound X Z) ≤ B.t_top
  hs_open_cond :
    let F₀ := constFactory E X Z z_pow (batch G) hz_eq (etaCirc G) (etaCirc G)
      (heightCirc G) (ellCirc G) hN le_rfl (heightCirc_nonneg G)
      (ellCirc_nonneg G)
    let D₀_r := (K_D : ℝ) * ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ))
    let a₀_f := coordA (Pool.denom (Bool × Cell X) Z) v_kit.resPrime.val D₀_r
      (((G ^ 40 : ℕ) : ℝ) * ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ)))
      (fun _ => discount (rkCard J_sym n_coord) D₀_r)
    let b₀_f := coordB (G := G) (r₄ := r₄Card J_sym n_coord) (b_start + (τ + 1 + a_step) * l_step + 1)
    let s_op := (G : ℝ) ^ 300 * (batch G : ℝ)
    ∀ (q : Fin G → Fin (r₄Card J_sym n_coord)) (i : Pool.Places T_kit),
      2 * ((G : ℝ) ^ 250 + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * etaCirc G * (s_op / 2)) *
        (poolKit_fullExtent r_kit (a₀_f q) (b₀_f q) i : ℝ) ≤ s_op
  hs_open_Hf :
    let F₀ := constFactory E X Z z_pow (batch G) hz_eq (etaCirc G) (etaCirc G)
      (heightCirc G) (ellCirc G) hN le_rfl (heightCirc_nonneg G)
      (ellCirc_nonneg G)
    let s_op := (G : ℝ) ^ 300 * (batch G : ℝ)
    s_op + (G : ℝ) ^ 250 +
      (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * etaCirc G * (s_op / 2) + s_op / 2 ≤ heightCirc G
  hδ_open_le :
    let F₀ := constFactory E X Z z_pow (batch G) hz_eq (etaCirc G) (etaCirc G)
      (heightCirc G) (ellCirc G) hN le_rfl (heightCirc_nonneg G)
      (ellCirc_nonneg G)
    let J := partsJ X Z z_pow (etaCirc G) hz_eq hN
    let D₀_r := (K_D : ℝ) * ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ))
    let a₀_f := coordA (Pool.denom (Bool × Cell X) Z) v_kit.resPrime.val D₀_r
      (((G ^ 40 : ℕ) : ℝ) * ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ)))
      (fun _ => discount (rkCard J_sym n_coord) D₀_r)
    let b₀_f := coordB (G := G) (r₄ := r₄Card J_sym n_coord) (b_start + (τ + 1 + a_step) * l_step + 1)
    let s_op := (G : ℝ) ^ 300 * (batch G : ℝ)
    ∀ q : Fin G → Fin (r₄Card J_sym n_coord),
      4 * (∑ i : Pool.Places T_kit, cirFallSum r_kit (a₀_f q) (b₀_f q) i ((G : ℝ) ^ 250) (F₀.D PUnit.unit)) +
      3 * (J.mass * ((circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * etaCirc G * (s_op / 2)) *
        r_kit.ctx.logSize (poolKit_fullExtent r_kit (a₀_f q) (b₀_f q))) +
      6 * (multiLeafFleet r_kit F₀ (a₀_f q) (b₀_f q)).work.err +
      (G : ℝ) ^ (-15 : ℤ) * ((batch G : ℝ) * J.mass) ≤
        (G : ℝ) ^ (-10 : ℤ) * ((batch G : ℝ) * J.mass)
  hρ_allow :
    let J := partsJ X Z z_pow (etaCirc G) hz_eq hN
    let b_std := RingOfIntegers.basis E
    let C_b := (exists_basis_arch_const b_std).choose
    let B_arch := basisSumSup E
    let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
    let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
    let M_init := W_mat + Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1)
    let M_inc := Real.log (((batch G * batch G : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
      2 * (W_δ + Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1))
    let W_tape := Real.log (max 1 (C_b * (max 1 C_kit +
      (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch))) +
      (G : ℝ) * (R_p + meshMaxVol A) + (G : ℝ) ^ 41 +
      (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p)
    let W_q := (Fintype.card (Parts X Z) : ℝ) * (W_tape + M_init + M_inc + 3 * ellCirc G)
    (Fintype.card (Parts X Z) : ℝ) * levelTop (heightCirc G) (Fintype.card (Parts X Z)) *
      (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
      (2 * W_q + 48) * Real.exp (-(ellCirc G) / 4) / J.mass ≤ (G : ℝ) ^ (-10 : ℤ)
  hϵ_quote :
    let F₀ := constFactory E X Z z_pow (batch G) hz_eq (etaCirc G) (etaCirc G)
      (heightCirc G) (ellCirc G) hN le_rfl (heightCirc_nonneg G)
      (ellCirc_nonneg G)
    let F_impl := multiLeafFactory r_kit F₀
    let J := partsJ X Z z_pow (etaCirc G) hz_eq hN
    let b_std := RingOfIntegers.basis E
    let C_b := (exists_basis_arch_const b_std).choose
    let B_arch := basisSumSup E
    let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
    let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
    let M_init := W_mat + Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1)
    let M_inc := Real.log (((batch G * batch G : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
      2 * (W_δ + Shadow.multCost b_std + Real.log ((batch G : ℝ) + 1))
    let W_tape := Real.log (max 1 (C_b * (max 1 C_kit +
      (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch))) +
      (G : ℝ) * (R_p + meshMaxVol A) + (G : ℝ) ^ 41 +
      (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p)
    let G_pass := Real.log (max 1 C_b) + R_p + max 0 C_alloc + Shadow.multCost b_std + Real.log 2
    let W_step := W_tape + ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * G_pass
    let tagMax := (Fintype.card (Parts X Z) * Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s +
      fillerCount A B.a_yg + 1) * 3
    let L_tag := (((G + 1) * (fillerCount A B.a_yg + 1) * tagMax : ℕ) : ℝ)
    let W_q := (Fintype.card (Parts X Z) : ℝ) * (W_step + M_init + M_inc + 3 * ellCirc G)
    ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * ((Fintype.card (Parts X Z) : ℝ) *
      levelTop (heightCirc G) (Fintype.card (Parts X Z)) *
      (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
      (2 * W_q + 48) * Real.exp (-(ellCirc G) / 4) / J.mass +
      Calendar.eps G * L_tag * multiplier F_impl R_p W_step) +
      L_tag * (3 * Calendar.eps G * B.t_top) ≤ (G : ℝ) ^ (-10 : ℤ)
  hsmall_exp :
    let F₀ := constFactory E X Z z_pow (batch G) hz_eq (etaCirc G) (etaCirc G)
      (heightCirc G) (ellCirc G) hN le_rfl (heightCirc_nonneg G)
      (ellCirc_nonneg G)
    let F_impl := multiLeafFactory r_kit F₀
    ∀ τ_e : E →+* ℂ,
      Real.log (2 * max 1 (basisSum E τ_e)) +
      (Fintype.card (Parts X Z) : ℝ) *
        Real.log (coordArchConst E * (max 1 C_kit + (G : ℝ) *
          (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
            (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
            (Real.exp R_p * basisSumSup E)))) +
      (F_impl.D PUnit.unit).width F_impl.b (fun _ => 0) F_impl.ℓ ≤
      (Real.log (G : ℝ)) ^ 13 / (Module.finrank ℚ E : ℝ)
  hD_sw_room :
    let B_sw := Real.exp (3 * (2 * (G : ℝ)) ^ 3)
    let D₀_r := (K_D : ℝ) * ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ))
    let D_val := Real.exp (-D₀_r) / (invCap E (r₄Card J_sym n_coord) B_sw * (r₄Card J_sym n_coord : ℝ))
    let N_menu := max (Fintype.card (Parts X Z)) 1
    let W_0 := (1 + ((G ^ 40 : ℕ) : ℝ) + (G : ℝ) * (K_D : ℝ)) *
        ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ)) +
      ((Pool.denom (Bool × Cell X) Z : ℝ) * ((b_start + (τ + 1 + a_step) * l_step + 1 : ℕ) : ℝ)) *
        Real.log (Carry.support T_kit : ℝ) +
      Shear.unitWidth (batch G) (Pool.denom (Bool × Cell X) Z * d_kit) v_kit.resPrime.val
    ∀ i < τ + 1 + a_step,
      Half.noiseCap v_per N_menu * (Carry.prefixPower T b_start l_step i : ℝ) ≤
        Real.exp W_0 * D_val ^ G
  hprice_aux :
    let B_sw := Real.exp (3 * (2 * (G : ℝ)) ^ 3)
    let D₀_r := (K_D : ℝ) * ((Pool.denom (Bool × Cell X) Z : ℝ) * Real.log (v_kit.resPrime.val : ℝ))
    let D_val := Real.exp (-D₀_r) / (invCap E (r₄Card J_sym n_coord) B_sw * (r₄Card J_sym n_coord : ℝ))
    let N_menu := max (Fintype.card (Parts X Z)) 1
    let M_cr := (N_menu : ℝ) * (((G ^ 2 : ℕ) : ℝ) * (Fintype.card Gal(E/ℚ) : ℝ) * meshMaxVol A +
      (Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) : ℝ) * R_p)
    let fr_abs := (Module.finrank ℚ E : ℝ) * |Real.log D_val| + (r₄Card J_sym n_coord : ℝ) * M_cr
    (Module.finrank ℚ E : ℝ) * ((G : ℝ) ^ 41 + (G : ℝ) ^ 40) +
      (G : ℝ) * (fr_abs + (r₄Card J_sym n_coord : ℝ) * (Module.finrank ℚ E : ℝ) * D₀_r +
        (r₄Card J_sym n_coord : ℝ) * fr_abs) ≤ (G : ℝ) ^ 42
  hH_sel_bound : max 1 H_req ≤ (G : ℝ) ^ 5 / 2
  hcap_GH : (G : ℝ) * max 1 H_req ≤ (G : ℝ) ^ 42
  hcap_g6 : 2 * max 1 H_req * ((g : ℝ) ^ 2) ^ 3 ≤ (G : ℝ) ^ 42
  hD_lvl_half : 2 * max 1 H_req * ((g : ℝ) ^ 2) ^ 3 ≤ (G : ℝ) ^ 5 / 2
  ht_top_mid : (G : ℝ) ^ 5 + (G : ℝ) ^ 5 / 2 + (G : ℝ) * max 1 H_req +
    2 * max 1 H_req * ((g : ℝ) ^ 2) ^ 3 ≤ (G : ℝ) ^ 250
  hgap_main :
    let H_s := max 1 H_req
    let ξ := ε_clean / (2 * ((r₂Card J_sym n_coord : ℝ) + 2) * 6)
    let η := ξ / (4 * (r₄Card J_sym n_coord : ℝ))
    2 * remainder H_s ((g : ℝ) ^ 2) ((G : ℝ) ^ 42) (overhead E + (Real.log (G : ℝ)) ^ 13) 0
      ((G : ℝ) ^ (-5 : ℤ) + 2 * ((G : ℝ) ^ (-5 : ℤ) + (G : ℝ) * (G : ℝ) ^ (-10 : ℤ))) <
      (G : ℝ) * η
  hrem_sub :
    let H_s := max 1 H_req
    let δ_s := (G : ℝ) ^ (-10 : ℤ) + 2 * ((G : ℝ) ^ (-10 : ℤ) + (G : ℝ) * (G : ℝ) ^ (-10 : ℤ))
    remainder H_s ((g : ℝ) ^ 2) ((G : ℝ) ^ 42) (overhead E + (Real.log (G : ℝ)) ^ 13) 0 δ_s ≤
      (4 * H_s + 6) * (g : ℝ) ^ 7
  hsecant_sub :
    let H_s := max 1 H_req
    let ξ := ε_clean / (2 * ((r₂Card J_sym n_coord : ℝ) + 2) * 6)
    (H_s / ((G : ℝ) ^ 5 / 2)) * (2 * (r₂Card J_sym n_coord : ℝ) * ((4 * H_s + 6) * (g : ℝ) ^ 7)) ≤ ξ / 2
  hres_rem :
    let H_s := max 1 H_req
    (rkCard J_sym n_coord : ℝ) * ((4 * H_s + 6) * (g : ℝ) ^ 7) ≤ (G : ℝ)
  ha_wide :
    let H_s := max 1 H_req
    let ξ := ε_clean / (2 * ((r₂Card J_sym n_coord : ℝ) + 2) * 6)
    let δ_r := ξ / (4 * (r₂Card J_sym n_coord : ℝ) * H_s * (Module.finrank ℚ E : ℝ))
    Split.Wide E (r₂Card J_sym n_coord) δ_r (2 * (G : ℝ))
  hv_per_big :
    (2 * Real.exp (3 * (2 * (G : ℝ)) ^ 3)) ^
      (3 ^ r₄Card J_sym n_coord * Module.finrank ℚ E) < (v_per.resPrime.val : ℝ)
  ρ : Fin (G ^ 2) × Fin (r₂Card J_sym n_coord) → FinPlace E
  hρ_range : ∀ i, ((ρ i).resPrime.val : ℝ) ∈
    Set.Icc (Real.exp ((2 * (G : ℝ)) ^ 3)) (Real.exp (2 * (2 * (G : ℝ)) ^ 3))
  hρ_noise : ∀ N : ℕ, Half.noise v_per ρ N ≤ Half.noiseCap v_per N
  hρ_orbit : ∀ L : ℕ, Half.Orbit v_per ρ (Carry.support T ^ L) ∧
    (Carry.support T ^ L).Coprime v_per.resPrime.val ∧ 0 < Carry.support T ^ L
  hbase_sq : ∀ j, |(Erdos137.Price.packet hζ 1 t (V j)).B / (Module.finrank ℚ E : ℝ)| ≤ (2 * (G : ℝ)) ^ 2
  hhe :
    let H_s := max 1 H_req
    let ξ := ε_clean / (2 * ((r₂Card J_sym n_coord : ℝ) + 2) * 6)
    ((G ^ 2 : ℕ) : ℝ)⁻¹ * (H_s / 2) * (r₂Card J_sym n_coord : ℝ) *
      (overhead E + (Real.log (G : ℝ)) ^ 13) ≤ ξ
  hhsmall_eps :
    let ξ := ε_clean / (2 * ((r₂Card J_sym n_coord : ℝ) + 2) * 6)
    (r₄Card J_sym n_coord : ℝ) * (G : ℝ) ^ (-10 : ℤ) ≤ ξ / 4

namespace JointSetup

section Accessors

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

@[reducible] def m₁ (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℕ := G ^ 2
@[reducible] def f₁ (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℕ := fillerCount A S.B.a_yg
@[reducible] def D₀_grid (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := 8 * (G : ℝ)
@[reducible] def top (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := (G : ℝ) ^ 250
@[reducible] def t_top (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := (G : ℝ) ^ 300
@[reducible] def D₁ (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := (G : ℝ) ^ 5
@[reducible] def H_sel (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := max 1 H_req
@[reducible] def Δ₀_shift (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := (Real.log (G : ℝ)) ^ 13
@[reducible] def B_sw (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := Real.exp (3 * (2 * (G : ℝ)) ^ 3)
@[reducible] def cap (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := (G : ℝ) ^ 42
@[reducible] def k_full (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) (i : ℕ) : ℕ := Carry.prefixPower T b_start l_step i
@[reducible] def k_sel (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) (j : Fin (τ + 1)) : ℕ := Carry.prefixPower T b_start l_step j.val
@[reducible] def u₀ (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : Fin (r₄Card J_sym n_coord) := ⟨0, (neZero_r₄Card (J_sym := J_sym) (n_coord := n_coord)).pos⟩
@[reducible] def denom (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℕ := Pool.denom (Bool × Cell X) Z
@[reducible] def step_v (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := (S.denom : ℝ) * Real.log (S.v_kit.resPrime.val : ℝ)
@[reducible] def D₀_res (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := (S.K_D : ℝ) * S.step_v
@[reducible] def K_shift (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℕ := G ^ 40
@[reducible] def b_min (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℕ := b_start + (τ + 1 + a_step) * l_step + 1
@[reducible] def a₀ (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ :=
  coordA S.denom S.v_kit.resPrime.val S.D₀_res ((S.K_shift : ℝ) * S.step_v)
    (fun _ => discount (rkCard J_sym n_coord) S.D₀_res)
@[reducible] def b₀ (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ :=
  coordB (G := G) (r₄ := r₄Card J_sym n_coord) S.b_min
@[reducible] def W_0 (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ :=
  (1 + (S.K_shift : ℝ) + (G : ℝ) * (S.K_D : ℝ)) * S.step_v +
    ((S.denom : ℝ) * (S.b_min : ℝ)) * Real.log (Carry.support T_kit : ℝ) +
    Shear.unitWidth (batch G) (S.denom * S.d_kit) S.v_kit.resPrime.val
@[reducible] def r_menu (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : (E →+* ℂ) → ℝ := fun _ => Real.exp S.W_0
theorem hBp_real (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) :
    (((S.B.p none : Nat.Primes) : ℕ) : ℝ) = (((p none : Nat.Primes) : ℕ) : ℝ) :=
  congrArg (fun x : Nat.Primes => ((x : ℕ) : ℝ)) (congrFun S.hB_p none)
theorem hr_menu (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) (τ_e : E →+* ℂ) : 0 < S.r_menu τ_e := Real.exp_pos _
@[reducible] def f_sec (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : Parts X Z → Sector := partsLeafSectors X Z z_pow (etaCirc G) hz_eq S.hN
@[reducible] def J (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : Sector := partsJ X Z z_pow (etaCirc G) hz_eq S.hN
@[reducible] def F₀ (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) := constFactory E X Z z_pow (batch G) hz_eq (etaCirc G) (etaCirc G)
  (heightCirc G) (ellCirc G) S.hN le_rfl (heightCirc_nonneg G) (ellCirc_nonneg G)
@[reducible] def F_impl (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) := multiLeafFactory S.r_kit S.F₀
@[reducible] def hs₀ (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ∀ (q_u : PUnit.{1}) (l : Parts X Z) (i : Fin (batch G)),
    (fun pt : Parts X Z × Fin (batch G) => S.f_sec pt.1)
      (pairProj (Parts X Z) (batch G) q_u l i) = S.f_sec l := fun _ _ _ => rfl
@[reducible] def init₀ (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) := multiLeafInitTape S.r_kit S.f_sec S.B.t_top S.a₀ S.b₀
@[reducible] def s_open (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : (Fin G → Fin (r₄Card J_sym n_coord)) → ℝ := fun _ => (G : ℝ) ^ 300 * (batch G : ℝ)
@[reducible] def ε_aux (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : (Fin G → Fin (r₄Card J_sym n_coord)) → ℝ :=
  fun _ => (G : ℝ) ^ (-15 : ℤ) * ((batch G : ℝ) * S.J.mass)
@[reducible] def ξ_sel (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := ε_clean / (2 * ((r₂Card J_sym n_coord : ℝ) + 2) * 6)
@[reducible] def η_sel (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := S.ξ_sel / (4 * (r₄Card J_sym n_coord : ℝ))
@[reducible] def δ_round (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := S.ξ_sel / (4 * (r₂Card J_sym n_coord : ℝ) * S.H_sel * (Module.finrank ℚ E : ℝ))
@[reducible] def δ_sub (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℝ := (G : ℝ) ^ (-10 : ℤ) + 2 * ((G : ℝ) ^ (-10 : ℤ) + (G : ℝ) * (G : ℝ) ^ (-10 : ℤ))
@[reducible] def D_sw (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : Fin G → ℝ :=
  fun _ => Real.exp (-S.D₀_res) / (invCap E (r₄Card J_sym n_coord) S.B_sw * (r₄Card J_sym n_coord : ℝ))
@[reducible] def N_menu (_ : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p) : ℕ := max (Fintype.card (Parts X Z)) 1

variable (S : JointSetup A e_rk z_pow hz_eq T T_kit C₀ H_req D₀_req ε_clean b_start l_step a_step G g τ p)
include S

abbrev Cf (P : GridPassEnv S.B) :=
  markedFill A S.B.e_rk S.D₀_res P.J₀ P.shiftFill P.bandFill
    (GridPassEnv.tauFill (B := S.B)) P.bandFill_bound P.bandFill_sep S.r_menu S.hr_menu

abbrev tape (P : GridPassEnv S.B) (a : History G (Fin (G ^ 2)))
    (q : Fin G → Fin (r₄Card J_sym n_coord)) :=
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  coordTape S.init₀ P.jointPasses a q

abbrev coordY (P : GridPassEnv S.B) (a : History G (Fin (G ^ 2)))
    (q : Fin G → Fin (r₄Card J_sym n_coord)) :=
  (detTapeFleet (S.tape P a q) S.F_impl S.hs₀).work.Y

abbrev coordEnv (P : GridPassEnv S.B) (a : History G (Fin (G ^ 2)))
    (q : Fin G → Fin (r₄Card J_sym n_coord)) :=
  (detTapeFleet (S.tape P a q) S.F_impl S.hs₀).work.env

abbrev coordOut (P : GridPassEnv S.B) (a : History G (Fin (G ^ 2)))
    (q : Fin G → Fin (r₄Card J_sym n_coord)) (y : S.coordY P a q) : Shadow.Vec E (batch G) :=
  (detTapeFleet (S.tape P a q) S.F_impl S.hs₀).out PUnit.unit y

abbrev packets (P : GridPassEnv S.B) :
    History G (Fin (G ^ 2)) → Packets E (Fin (τ + 1)) G (r₄Card J_sym n_coord) (batch G) :=
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  globalPackets S.init₀ P.jointPasses (fun _ => S.F_impl) S.hs₀
    (fun _ => Cut.full S.J) (fun _ => le_rfl) S.k_sel S.top S.J.mass 0

theorem hJ_pos : 0 < S.J.mass := by
  dsimp only [J]; rw [partsJ_mass]; have := S.hN.pos; positivity

theorem hf_sec_mass (l : Parts X Z) : (S.f_sec l).mass = S.J.mass :=
  (partsLeafSectors_mass X Z z_pow (etaCirc G) hz_eq S.hN l).trans
    (partsJ_mass X Z z_pow (etaCirc G) hz_eq S.hN).symm

theorem hΔ₀_nn : 0 ≤ S.Δ₀_shift :=
  pow_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ (G : ℝ) by have := S.hG4; exact_mod_cast (by omega : 1 ≤ G))) 13

theorem hB_sw_ge1 : 1 ≤ S.B_sw := Real.one_le_exp (by positivity)

theorem hH_sel_pos : 0 < S.H_sel := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem htop_pos : 0 < S.top := pow_pos (show (0 : ℝ) < (G : ℝ) by have := S.hG4; exact_mod_cast (by omega : 0 < G)) 250

theorem hg_ge1 : 1 ≤ (g : ℝ) := by
  have hg0 : g ≠ 0 := by
    intro h0; have := S.hG4; rw [S.hG_eq, h0] at this; norm_num at this
  exact_mod_cast Nat.pos_of_ne_zero hg0

theorem hD_sw_pos (q : Fin G) : 0 < S.D_sw q := by
  haveI := neZero_r₄Card (J_sym := J_sym) (n_coord := n_coord)
  exact div_pos (Real.exp_pos _)
    (mul_pos (invCap_pos E _ S.hB_sw_ge1) (Nat.cast_pos.mpr (NeZero.pos _)))

theorem hamount_exact (q : Fin G → Fin (r₄Card J_sym n_coord)) :
    Pool.amount S.v_kit T_kit (batch G) (S.denom * S.d_kit) (S.denom * S.a₀ q) (S.denom * S.b₀ q) =
      S.W_0 + ∑ r : Fin G, discount (rkCard J_sym n_coord) S.D₀_res (q r) :=
  coordA_exact_amount (J₀ := Bool × Cell X) (Z₀ := Z) (n_kit := batch G) (d_kit := S.d_kit)
    (b_min := S.b_min) (K_D := S.K_D) (K_shift := S.K_shift)
    (by linarith only [S.hv_log_lo]) q

theorem hamount_le_G41 (q : Fin G → Fin (r₄Card J_sym n_coord)) :
    Pool.amount S.v_kit T_kit (batch G) (S.denom * S.d_kit) (S.denom * S.a₀ q) (S.denom * S.b₀ q) ≤
      (G : ℝ) ^ 41 := by
  rw [S.hamount_exact q]
  have hs : (∑ r : Fin G, discount (rkCard J_sym n_coord) S.D₀_res (q r)) ≤ 0 :=
    Finset.sum_nonpos fun r _ => (discount_bounds (rkCard J_sym n_coord) S.hD₀_pos.le (q r)).2
  linarith only [S.hW₀_hi, hs]

theorem hlog_log_G_pos : 0 < Real.log (S.v_kit.resPrime.val : ℝ) := by linarith only [S.hv_log_lo]

/-- Construct `GridPassEnv S.B` directly from the exact arguments supplied to `GridAtTimeWitness.pick`. -/
def mkPassEnv (x_pos : Fin (G * (S.m₁ + S.f₁)) → ℝ)
    (hgap : ∀ u v, u < v → x_pos u + S.D₀_grid ≤ x_pos v)
    (hm_hits : ∀ r z s,
      Hits (Real.log (p (some s)).val) ((eps G) ^ 2)
        (x_pos (candidate G S.m₁ S.f₁ (r, z)) - 0))
    (hf_hits : ∀ r idx s,
      Hits (Real.log (p (some s)).val) ((eps G) ^ 2)
        (x_pos (filler G S.m₁ S.f₁ (r, idx)) - S.B.fillReq r idx s))
    (s_g : Fin (G * (S.m₁ + S.f₁)) → ℕ)
    (J₀ : Grid G (Fin S.m₁) t)
    (Y₁ : Fin (G * (S.m₁ + S.f₁)) → Band)
    (hJ_U : J₀.U = Finset.univ)
    (hJ_shift : J₀.shift = s_g ∘ candidate G S.m₁ S.f₁)
    (hJ_band : J₀.band = Y₁ ∘ candidate G S.m₁ S.f₁)
    (hJ_cover : J₀.cover.hi = (p none).val * J₀.cover.lo)
    (hY_bound : ∀ u, Y₁ u ≤ J₀.cover)
    (hY_apart : ∀ u v, u ≠ v → Disjoint (Y₁ u : Set ℝ) (Y₁ v : Set ℝ))
    (hY_len : ∀ r idx, (Y₁ (filler G S.m₁ S.f₁ (r, idx))).len = S.B.fillWidth r idx)
    (hY_pos : ∀ u, ((p none).val : ℝ) ^ s_g u * (Y₁ u).lo = Real.exp (x_pos u))
    (hJ_pos : ∀ u, ((p none).val : ℝ) ^ J₀.shift u * (J₀.band u).lo =
      Real.exp (x_pos (candidate G S.m₁ S.f₁ u))) : GridPassEnv S.B where
  x_pos := x_pos
  s_g := s_g
  J₀ := J₀
  Y₁ := Y₁
  hgap_x := hgap
  hm_hits := fun r z s => by
    obtain ⟨j, hj⟩ := hm_hits r z s
    have hps : S.B.p (some s) = p (some s) := congrFun S.hB_p (some s)
    rw [sub_zero, ← hps] at hj
    exact ⟨j, hj.trans S.h_eps10⟩
  hf_hits := fun r idx s => by
    obtain ⟨j, hj⟩ := hf_hits r idx s
    have hps : S.B.p (some s) = p (some s) := congrFun S.hB_p (some s)
    rw [← hps] at hj
    exact ⟨j, hj.trans S.h_eps10⟩
  hJ_U := hJ_U
  hJ_shift := hJ_shift
  hJ_band := hJ_band
  hJ_cover := by rw [S.hBp_real]; exact hJ_cover
  hY_bound := hY_bound
  hY_apart := hY_apart
  hY_len := hY_len
  hY_pos := fun u => by rw [S.hBp_real]; exact hY_pos u
  hJ_pos := fun u => by rw [S.hBp_real]; exact hJ_pos u

theorem jointPasses_legal_varUMod (P : GridPassEnv S.B)
    (r : Fin G) (z : Fin (G ^ 2)) (v : Fin (r₄Card J_sym n_coord))
    (q : Fin G → Fin (r₄Card J_sym n_coord)) (u : Fin (batch G)) :
    letI : Nonempty (Parts X Z) := parts_nonempty X Z
    legal (P.jointPasses r z v) (varUMod S.r_kit S.a₀ S.b₀ q u) := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  right
  have hmem : ∀ a_p ∈ P.jointPasses r z v,
      a_p.v.resPrime.val.Coprime (varUMod S.r_kit S.a₀ S.b₀ q u) := by
    intro a_p ha_p
    have hT_lt := P.jointPasses_primes_lt r z v ha_p
    have hv_lt : S.v_kit.resPrime.val < a_p.v.resPrime.val := by
      unfold GridPassEnv.jointPasses at ha_p
      have hstep1 : ∀ (s_grp : Fin (Fintype.card J_sym + 1)) a', a' ∈ P.step1Passes r s_grp →
          S.v_kit.resPrime.val < a'.v.resPrime.val := by
        intro s_grp a' ha'
        unfold GridPassEnv.step1Passes at ha'
        rw [List.mem_pmap] at ha'
        rcases ha' with ⟨idx, hmem_f, rfl⟩
        rcases hsym : (eFiller A S.B.a_yg).symm idx with ⟨grp, y', g', piece⟩
        cases grp using Fin.cases with
        | zero =>
          have hlt := of_decide_eq_true (List.mem_filter.mp hmem_f).2
          have h0 : fillerGrp A S.B.a_yg idx = 0 := by unfold fillerGrp; rw [hsym]
          rw [h0] at hlt
          exact absurd hlt (by simp)
        | succ j_f =>
          rcases piece with ⟨i_p, d_p⟩
          rw [P.step1PassAt_resPrime_eq r idx _ hsym]
          exact S.v_kit_lt_alloc y' g' j_f i_p
      split_ifs at ha_p <;> rw [List.mem_append, List.mem_singleton] at ha_p
      · rcases ha_p with h1 | rfl
        · exact hstep1 0 a_p h1
        · rw [P.step2Pass_v, (S.B.step2Place_spec 0).1, S.hB_p]; exact S.v_kit_lt_p (some 0)
      · rcases ha_p with h1 | rfl
        · exact hstep1 _ a_p h1
        · rw [P.step2Pass_v, (S.B.step2Place_spec _).1, S.hB_p]; exact S.v_kit_lt_p (some _)
    exact varUMod_coprime_of_lt S.r_kit S.a₀ S.b₀ q u hv_lt hT_lt
  change (List.map (fun (a_p : Pass E (Parts X Z × Fin (batch G)) (pairProj (Parts X Z) (batch G)) S.B.t_top) =>
    a_p.v.resPrime.val) (P.jointPasses r z v)).prod.Coprime _
  generalize P.jointPasses r z v = ds at hmem ⊢
  induction ds with
  | nil => simp
  | cons a_p ds ih =>
    rw [List.map_cons, List.prod_cons]
    exact (hmem a_p List.mem_cons_self).mul_left
      (ih fun w hw => hmem w (List.mem_cons_of_mem a_p hw))

theorem jointPasses_legal_prefix (P : GridPassEnv S.B)
    (r : Fin G) (z : Fin (G ^ 2)) (v : Fin (r₄Card J_sym n_coord))
    {i_idx : ℕ} (hi : i_idx < τ + 1 + a_step) :
    letI : Nonempty (Parts X Z) := parts_nonempty X Z
    legal (P.jointPasses r z v) (S.k_full i_idx) := by
  letI : Nonempty (Parts X Z) := parts_nonempty X Z
  exact P.jointPasses_legal r z v fun q_p hq =>
    Nat.Coprime.pow_right _ (q_p.property.coprime_iff_not_dvd.mpr fun hd =>
      (Nat.le_of_dvd (Carry.support_pos T) hd).not_gt
        (lt_of_le_of_lt (Nat.le_of_dvd (Carry.support_pos T_kit) S.hT_dvd) hq))

set_option maxHeartbeats 800000 in
/-- Build `SweepScale` for any prefix-power family indexed by `Λ` with indices `< τ + 1 + a_step`. -/
def mkSweepScale (P : GridPassEnv S.B) {Λ : Type} (idx : Λ → ℕ)
    (hidx : ∀ l, idx l < τ + 1 + a_step) :
    haveI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
    SweepScale (S.Cf P) (fun l => S.k_full (idx l)) S.B_sw S.top S.cap :=
  letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
  letI : NeZero (S.v_per.resPrime.val ^ (S.Cf P).N) :=
    ⟨(pow_pos S.v_per.resPrime.property.pos _).ne'⟩
  { v := S.v_per
    Npos := le_max_right _ _
    hB := S.hB_sw_ge1
    prime := S.hv_per_big
    disc := S.hv_per_disc
    short := by rw [S.hv_per_p, ← S.hBp_real]; exact P.hJ_cover.le
    y := ModO.rep (RingOfIntegers.basis E)
    lift := ModO.modO_rep (RingOfIntegers.basis E)
    cop := fun l => (S.hρ_orbit (b_start + idx l * l_step)).2.1
    kpos := fun l => (S.hρ_orbit (b_start + idx l * l_step)).2.2
    D := S.D_sw
    pos := S.hD_sw_pos
    noise := Half.noiseCap S.v_per (S.Cf P).N
    basic := le_max_left _ _
    small := fun τ_e z => by
      refine (ModO.norm_rep_le (RingOfIntegers.basis E) z τ_e).trans ?_
      refine le_trans ?_ (le_max_right _ _)
      refine mul_le_mul_of_nonneg_left ?_ (ModO.repConstant_nonneg _)
      exact_mod_cast Nat.pow_le_pow_right S.v_per.resPrime.property.pos (Nat.le_succ _)
    wide := fun τ_e q j => by
      have hinv_pos : 0 < invCap E (r₄Card J_sym n_coord) S.B_sw := invCap_pos E _ S.hB_sw_ge1
      have hr4_pos : (0 : ℝ) < (r₄Card J_sym n_coord : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
      have hmul : invCap E (r₄Card J_sym n_coord) S.B_sw * ((r₄Card J_sym n_coord : ℝ) * S.D_sw q) =
          Real.exp (-S.D₀_res) := by
        dsimp only [D_sw]; field_simp [hinv_pos.ne', hr4_pos.ne']
      rw [hmul]
      exact Real.exp_le_exp.mpr (discount_bounds (rkCard J_sym n_coord) S.hD₀_pos.le j).1
    room := fun l τ_e => by
      have hrm := S.hD_sw_room (idx l) (hidx l)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact hrm
    price := fun l => by
      unfold Menu.priceCap
      have h1 : |∑ _τ : E →+* ℂ, (Real.log (Real.exp S.W_0) - Real.log (S.k_full (idx l) : ℝ))| ≤
          (Module.finrank ℚ E : ℝ) * ((G : ℝ) ^ 41 + (G : ℝ) ^ 40) := by
        simp only [Real.log_exp, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
          abs_mul, Nat.abs_cast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hk_nn : 0 ≤ Real.log (S.k_full (idx l) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (S.hρ_orbit (b_start + idx l * l_step)).2.2)
        have hW_nn : 0 ≤ S.W_0 := (by positivity : (0 : ℝ) ≤ (G : ℝ) ^ 40).trans S.hW₀_lo
        exact (abs_sub _ _).trans (add_le_add ((abs_of_nonneg hW_nn).le.trans S.hW₀_hi)
          ((abs_of_nonneg hk_nn).le.trans (S.hprefix_log (idx l) (hidx l))))
      have h2 : ∀ q : Fin G,
          let fr_abs := (Module.finrank ℚ E : ℝ) * |Real.log (S.D_sw ⟨0, by have := S.hG4; omega⟩)| +
              (r₄Card J_sym n_coord : ℝ) * ((S.N_menu : ℝ) *
                (((G ^ 2 : ℕ) : ℝ) * (Fintype.card Gal(E/ℚ) : ℝ) * meshMaxVol A +
                  (Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) : ℝ) * S.R_p))
          (S.Cf P).rateCap S.D_sw q ≤
            fr_abs + (r₄Card J_sym n_coord : ℝ) * (Module.finrank ℚ E : ℝ) * S.D₀_res +
            (r₄Card J_sym n_coord : ℝ) * fr_abs := by
        intro q fr_abs
        have hcr := maxCredit_markedFill_le P S.D₀_res S.r_menu S.hr_menu
          (S.hR_s (Fin.last (Fintype.card J_sym))) q
        have hfr : |(S.Cf P).floorRate S.D_sw q| ≤ fr_abs := by
          unfold Menu.floorRate
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, Nat.abs_cast]
          · rw [abs_mul, Nat.abs_cast, abs_of_nonneg]
            · exact mul_le_mul_of_nonneg_left hcr (Nat.cast_nonneg _)
            · exact (S.Cf P).credit_nonneg (fun _ => none) q S.u₀ |>.trans ((S.Cf P).credit_cap _ q S.u₀)
        have hfr_nn : 0 ≤ fr_abs := (abs_nonneg _).trans hfr
        have hsum_w : (∑ j : Fin (r₄Card J_sym n_coord), ∑ τ_e : E →+* ℂ, (S.Cf P).weight τ_e q j) ≤
            (r₄Card J_sym n_coord : ℝ) * (Module.finrank ℚ E : ℝ) * S.D₀_res := by
          have := S.hD₀_pos
          exact (Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun τ_e _ =>
            (discount_bounds (rkCard J_sym n_coord) S.hD₀_pos.le j).2).trans (by positivity)
        have hr4_ge1 : (1 : ℝ) ≤ (r₄Card J_sym n_coord : ℝ) := by exact_mod_cast NeZero.pos (r₄Card J_sym n_coord)
        have hneg_fr : -(S.Cf P).floorRate S.D_sw q ≤ fr_abs := (neg_le_abs _).trans hfr
        have hD₀p := S.hD₀_pos
        have ht1 : (0 : ℝ) ≤ (r₄Card J_sym n_coord : ℝ) * (Module.finrank ℚ E : ℝ) * S.D₀_res := by positivity
        have ht2 : (0 : ℝ) ≤ (r₄Card J_sym n_coord : ℝ) * fr_abs := mul_nonneg (Nat.cast_nonneg _) hfr_nn
        unfold Menu.rateCap
        refine max_le (by linarith only [hneg_fr, hfr_nn, ht1, ht2]) ?_
        nlinarith
      have hs2 := Finset.sum_le_sum (s := Finset.univ) fun q _ => h2 q
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs2
      exact (add_le_add h1 hs2).trans S.hprice_aux
    top_pos := S.htop_pos.le }

end Accessors

end JointSetup

end
end Erdos137.FinalPlan
