import UpFinalPlanBounds
import UpFinalPlanBox
import UpFinalCloseQuant
import UpFinalStageNoBasal
import UpFinalSheetHelpers
import UpTensorEventual
import UpTensorVaryingClip
import UpTensorPacked
import UpChebSweepChoose
import UpChebSweepSound
import UpReserveBound
import UpPolarSimplex
import OAI.NumberTheory.Beal.Degree.Segre

/-!
# Joint Polar Selection (`JointSetup`, `JointSelection`, `joint_polar_setup`, `joint_polar_selection`)

Instantiates `UpFinalPlanBounds.polar_select_global_fill_shift_lower`,
`UpFinalPlanBox.explicit_pool_kit_eventually`, `UpFinalPlanGrid`, `UpFinalFillMenu`, and
`UpFinalPlanSetup` with exact zero-rounding `(a₀, b₀, D₀_res, W_0)` calibration, `G = g ^ 8`,
`m₁ = G ^ 2`, `SweepScale`, `RawPacketShift`, `Trial.BlocksShift` (via `TapeSameData` and
`A_main.prod A_res` / `A_blank`), and sub-slice `Varying` + convexity endpoint bounds (`leftMid`,
`rightPay`, and `ReserveSteps` residual cost).
-/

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

/-! ## Section 1: Asymptotics, Tight Extent, Exact Calibration, and Convexity -/

section Helpers

theorem denom_pos' {J₀ : Type} [Fintype J₀] (Z₀ : ℕ) : 0 < Pool.denom J₀ Z₀ := by
  unfold Pool.denom Erdos137.Scalar.Sink.smallLeaves
  positivity

theorem heightCirc_nonneg (G : ℕ) : 0 ≤ heightCirc G := by
  unfold heightCirc; positivity

theorem ellCirc_nonneg (G : ℕ) : 0 ≤ ellCirc G := by
  unfold ellCirc; positivity

theorem frequently_pow8 {P : ℕ → Prop} (h : ∀ᶠ g : ℕ in atTop, P (g ^ 8)) :
    ∃ᶠ G : ℕ in atTop, P G := by
  rw [Filter.frequently_atTop]
  rw [Filter.eventually_atTop] at h
  obtain ⟨g₀, hg₀⟩ := h
  intro N
  let g := max g₀ N
  refine ⟨g ^ 8, ?_, hg₀ g (le_max_left _ _)⟩
  calc N ≤ g := le_max_right _ _
    _ = g ^ 1 := (pow_one g).symm
    _ ≤ g ^ 8 := by
        cases g with
        | zero => simp
        | succ k => exact Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)

theorem eventually_pow8 {P : ℕ → Prop} (h : ∀ᶠ G : ℕ in atTop, P G) :
    ∀ᶠ g : ℕ in atTop, P (g ^ 8) :=
  (tendsto_pow_atTop (by decide : 8 ≠ 0)).eventually h

theorem parts_nonempty (X Z : ℕ) : Nonempty (Parts X Z) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hp := Erdos137.Up.portions (Bool × Cell X) Z
  simp at hp

theorem neZero_r₂Card {J_sym : Type} [Fintype J_sym] {n_coord : ℕ}
    [NeZero (rkCard J_sym n_coord)] : NeZero (r₂Card J_sym n_coord) :=
  ⟨by have := NeZero.pos (rkCard J_sym n_coord); unfold r₂Card; omega⟩

theorem neZero_r₄Card {J_sym : Type} [Fintype J_sym] {n_coord : ℕ}
    [NeZero (rkCard J_sym n_coord)] : NeZero (r₄Card J_sym n_coord) :=
  ⟨by have := NeZero.pos (rkCard J_sym n_coord); unfold r₄Card r₂Card; omega⟩

theorem eventually_log_pow_le_rpow (k : ℕ) {c α : ℝ} (hα : 0 < α) :
    ∀ᶠ G : ℕ in atTop, c * (Real.log (G : ℝ)) ^ k ≤ (G : ℝ) ^ α := by
  cases k with
  | zero =>
    have ht : Tendsto (fun G : ℕ => (G : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop c)] with G hG
    simpa using hG
  | succ k' =>
    have hα' : 0 < α / ((k' + 1 : ℕ) : ℝ) := by positivity
    have hbase : Tendsto (fun x : ℝ => (Real.log x / x ^ (α / ((k' + 1 : ℕ) : ℝ))) ^ (k' + 1))
        atTop (𝓝 0) := by
      simpa [zero_pow (Nat.succ_ne_zero k')] using
        (isLittleO_log_rpow_atTop hα').tendsto_div_nhds_zero.pow (k' + 1)
    have h0 : Tendsto (fun G : ℕ => c * ((Real.log (G : ℝ)) ^ (k' + 1) / (G : ℝ) ^ α))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ (k' + 1) / x ^ α) atTop (𝓝 0) := by
        refine hbase.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [div_pow, ← Real.rpow_natCast (x ^ (α / ((k' + 1 : ℕ) : ℝ))), ← Real.rpow_mul hx.le,
          div_mul_cancel₀ _ (by positivity)]
      simpa [mul_zero] using (h1.comp tendsto_natCast_atTop_atTop).const_mul c
    filter_upwards [eventually_gt_atTop (0 : ℕ), h0.eventually (gt_mem_nhds zero_lt_one)] with G hG h1
    have hGα : 0 < (G : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast hG) α
    have h2 := mul_le_mul_of_nonneg_right h1.le hGα.le
    rw [mul_div_assoc', div_mul_cancel₀ _ hGα.ne', one_mul] at h2
    exact h2

theorem eventually_const_mul_log_pow_le_log_pow (k : ℕ) (c : ℝ) :
    ∀ᶠ G : ℕ in atTop, c * (Real.log (G : ℝ)) ^ k ≤ (Real.log (G : ℝ)) ^ (k + 1) := by
  filter_upwards [go.eventually (eventually_ge_atTop (max 1 c))] with G hG
  have h1 : 1 ≤ Real.log (G : ℝ) := (le_max_left _ _).trans hG
  have hc : c ≤ Real.log (G : ℝ) := (le_max_right _ _).trans hG
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) k)

theorem eventually_const_le_pow (c : ℝ) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ G : ℕ in atTop, c ≤ (G : ℝ) ^ k := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max 1 c))] with G hG
  have h1 : (1 : ℝ) ≤ (G : ℝ) := (le_max_left _ _).trans hG
  have hc : c ≤ (G : ℝ) := (le_max_right _ _).trans hG
  calc c ≤ (G : ℝ) := hc
    _ = (G : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (G : ℝ) ^ k := pow_le_pow_right₀ h1 hk

theorem eventually_const_mul_pow_le_pow (c : ℝ) {a b : ℕ} (hab : a < b) :
    ∀ᶠ G : ℕ in atTop, c * (G : ℝ) ^ a ≤ (G : ℝ) ^ b := by
  filter_upwards [eventually_const_le_pow c (Nat.sub_pos_of_lt hab)] with G hG
  rw [show (G : ℝ) ^ b = (G : ℝ) ^ (b - a) * (G : ℝ) ^ a by rw [← pow_add, Nat.sub_add_cancel hab.le]]
  exact mul_le_mul_of_nonneg_right hG (by positivity)

theorem eventually_eps_mul_pow_le (c : ℝ) (m k : ℕ) :
    ∀ᶠ G : ℕ in atTop, c * (Calendar.eps G * (G : ℝ) ^ m) ≤ (G : ℝ) ^ (-(k : ℤ)) := by
  have ht : Tendsto (fun G : ℕ => c * (Calendar.eps G * (G : ℝ) ^ (m + k))) atTop (𝓝 0) := by
    simpa [mul_zero] using (Calendar.decay (m + k)).const_mul c
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (gt_mem_nhds zero_lt_one)] with G hG h1
  have hGk : 0 < (G : ℝ) ^ k := pow_pos (by exact_mod_cast hG) k
  rw [zpow_neg, zpow_natCast, ← one_div, le_div_iff₀ hGk]
  calc c * (Calendar.eps G * (G : ℝ) ^ m) * (G : ℝ) ^ k
      = c * (Calendar.eps G * (G : ℝ) ^ (m + k)) := by rw [pow_add]; ring
    _ ≤ 1 := h1.le

theorem eventually_batch_ge_pow (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, (G : ℝ) ^ m ≤ (batch G : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_eps_mul_pow_le 1 m 0] with G hG h1
  have hexp : (G : ℝ) ^ m ≤ Real.exp ((Real.log (G : ℝ)) ^ 2) := by
    have hG0 : 0 < (G : ℝ) := by exact_mod_cast hG
    simp only [one_mul, Nat.cast_zero, neg_zero, zpow_zero, Calendar.eps, Real.exp_neg] at h1
    rw [inv_mul_eq_div, div_le_one (Real.exp_pos _)] at h1
    exact h1
  exact hexp.trans (Nat.le_ceil _)

theorem eventually_log_batch_add_one_le :
    ∀ᶠ G : ℕ in atTop, Real.log ((batch G : ℝ) + 1) ≤ 2 * (Real.log (G : ℝ)) ^ 2 := by
  filter_upwards [go.eventually (eventually_ge_atTop (2 : ℝ))] with G hG
  have h1 : (batch G : ℝ) + 1 ≤ 3 * Real.exp ((Real.log (G : ℝ)) ^ 2) := by
    have hexp1 : 1 ≤ Real.exp ((Real.log (G : ℝ)) ^ 2) := Real.one_le_exp (sq_nonneg _)
    linarith [batch_le_exp_add_one G]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
  have h3 : Real.log 3 ≤ 4 := by
    have : (3 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ); linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  nlinarith

theorem eventually_rpow_batch_exp_neg_log4_le (k : ℕ) (c p_pow : ℝ) (c_exp : ℝ)
    (hc : 0 < c_exp) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop,
      c * ((G : ℝ) ^ p_pow * (batch G : ℝ) ^ k * Real.exp (-c_exp * (Real.log (G : ℝ)) ^ 4)) ≤
        (G : ℝ) ^ (-(m : ℤ)) := by
  have ht := (tendsto_batch_pow_mul_exp_neg_log4 k (p_pow + (m : ℝ)) c_exp hc).const_mul c
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (gt_mem_nhds zero_lt_one)] with G hG h1
  have hG0 : 0 < (G : ℝ) := by exact_mod_cast hG
  have hGm : 0 < (G : ℝ) ^ m := pow_pos hG0 m
  rw [zpow_neg, zpow_natCast, ← one_div, le_div_iff₀ hGm]
  have hrp : (G : ℝ) ^ p_pow * (G : ℝ) ^ m = (G : ℝ) ^ (p_pow + (m : ℝ)) := by
    rw [Real.rpow_add hG0, Real.rpow_natCast]
  calc c * ((G : ℝ) ^ p_pow * (batch G : ℝ) ^ k * Real.exp (-c_exp * (Real.log (G : ℝ)) ^ 4)) *
        (G : ℝ) ^ m
      = c * (((G : ℝ) ^ p_pow * (G : ℝ) ^ m) * (batch G : ℝ) ^ k *
          Real.exp (-c_exp * (Real.log (G : ℝ)) ^ 4)) := by ring
    _ = c * ((G : ℝ) ^ (p_pow + (m : ℝ)) * (batch G : ℝ) ^ k *
          Real.exp (-c_exp * (Real.log (G : ℝ)) ^ 4)) := by rw [hrp]
    _ ≤ 1 := h1.le

/-- Tight `O((log G)^4)` bound on `fillerCount A a_yg` (sharpening `fillerCount_eventually_le`). -/
theorem fillerCount_eventually_le_log {E J_sym : Type} [Field E] [NumberField E]
    [Fintype J_sym] [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E}
    {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    (A : Arrangement hζ V U fee D_leaf) (D_alloc : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ G : ℕ in atTop,
      ∀ {C_alloc : ℝ} {p₀ : Nat.Primes}
        {p : Option (Fin (Fintype.card J_sym + 1)) → Nat.Primes}
        (a_yg : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
          Allocation E C_alloc D_alloc G (Module.finrank ℚ E) p₀ (ordinary p) (symVol A y g)),
        (fillerCount A a_yg : ℝ) ≤ L * (Real.log (G : ℝ)) ^ 4 := by
  let L0 : ℝ :=
    ∑ y : Parts X Z, ∑ g : Gal(E/ℚ), ((Pattern.common (symPatterns A y g)).points.card : ℝ)
  let L4 : ℝ := (Fintype.card (Parts X Z × Gal(E/ℚ)) : ℝ) * (Fintype.card J_sym : ℝ) *
    ((25 * (D_alloc : ℝ) + 1) * (Module.finrank ℚ E : ℝ))
  refine ⟨L0 + L4, by dsimp [L0, L4]; positivity, ?_⟩
  filter_upwards [go.eventually (eventually_ge_atTop (1 : ℝ))] with G hlog1 C_alloc p₀ p a_yg
  have hlog4 : 1 ≤ (Real.log (G : ℝ)) ^ 4 := one_le_pow₀ hlog1
  unfold fillerCount groupTotal groupPairSize
  push_cast
  rw [Fin.sum_univ_succ]
  have h0 :
      (∑ q : Fin (Fintype.card (Parts X Z × Gal(E/ℚ))),
        ((Fintype.card (GroupPiece A a_yg 0
          ((Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q).1
          ((Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q).2) : ℕ) : ℝ)) = L0 := by
    have hcard0 : ∀ yg : Parts X Z × Gal(E/ℚ),
        ((Fintype.card (GroupPiece A a_yg 0 yg.1 yg.2) : ℕ) : ℝ) =
          ((Pattern.common (symPatterns A yg.1 yg.2)).points.card : ℝ) := fun yg => by
      exact_mod_cast (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe _)
    simp_rw [hcard0]
    rw [Equiv.sum_comp (Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm
      (fun yg : Parts X Z × Gal(E/ℚ) =>
        ((Pattern.common (symPatterns A yg.1 yg.2)).points.card : ℝ)),
      Fintype.sum_prod_type]
  have hs :
      (∑ j : Fin (Fintype.card J_sym),
        ∑ q : Fin (Fintype.card (Parts X Z × Gal(E/ℚ))),
        ((Fintype.card (GroupPiece A a_yg j.succ
          ((Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q).1
          ((Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q).2) : ℕ) : ℝ)) ≤
        L4 * (Real.log (G : ℝ)) ^ 4 := by
    have hterm : ∀ (j : Fin (Fintype.card J_sym))
        (q : Fin (Fintype.card (Parts X Z × Gal(E/ℚ)))),
        ((Fintype.card (GroupPiece A a_yg j.succ
          ((Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q).1
          ((Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q).2) : ℕ) : ℝ) ≤
          (25 * (D_alloc : ℝ) + 1) * (Module.finrank ℚ E : ℝ) * (Real.log (G : ℝ)) ^ 4 := by
      intro j q
      let yg := (Fintype.equivFin (Parts X Z × Gal(E/ℚ))).symm q
      have hcardj :
          Fintype.card (GroupPiece A a_yg j.succ yg.1 yg.2) =
            (a_yg yg.1 yg.2).n j * Module.finrank ℚ E := by
        have he : GroupPiece A a_yg j.succ yg.1 yg.2 ≃ Fin ((a_yg yg.1 yg.2).n j) × Fin (Module.finrank ℚ E) :=
          Equiv.refl _
        rw [Fintype.card_congr he, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      rw [hcardj]; push_cast
      have hsz := (a_yg yg.1 yg.2).size j
      nlinarith [show (0 : ℝ) ≤ (Module.finrank ℚ E : ℝ) by positivity]
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ => hterm j q).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by dsimp [L4]; ring)
  have hL0 : L0 ≤ L0 * (Real.log (G : ℝ)) ^ 4 :=
    le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hlog4
  dsimp only [L0, L4] at h0 hs hL0 ⊢
  linarith

/-- Tight linear-in-`n_kit` bound on `poolKit_fullExtent` using `denom * d_kit ≤ n_kit`. -/
theorem poolKit_fullExtent_tight {E J₀ : Type} [Field E] [NumberField E] [Fintype J₀]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {Z₀ n_kit d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r : Pool.Kit T_kit v_kit J₀ Z₀ n_kit d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T_kit) :
    let M_mult := 1 + ∑ t_i : ↥T_kit, Carry.multiplicity T_kit t_i.val
    poolKit_fullExtent r a₀ b₀ i ≤
      M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀ + 1) * n_kit := by
  intro M_mult
  have hM : 1 ≤ M_mult := Nat.le_add_right _ _
  have hd : Pool.denom J₀ Z₀ * d_kit ≤ n_kit := r.hd
  have hden : 1 ≤ Pool.denom J₀ Z₀ := denom_pos' (J₀ := J₀) Z₀
  have htail : Pool.denom J₀ Z₀ * d_kit ≤ M_mult * Pool.denom J₀ Z₀ * n_kit :=
    hd.trans (Nat.le_mul_of_pos_left n_kit (Nat.mul_pos (by omega) hden))
  cases i with
  | inl g =>
    dsimp only [poolKit_fullExtent, Pool.depths, Context.layers, Pool.orders, Sum.elim_inl]
    have hmain : n_kit * (Pool.denom J₀ Z₀ * a₀) ≤ M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀) * n_kit := by
      calc n_kit * (Pool.denom J₀ Z₀ * a₀)
          = 1 * Pool.denom J₀ Z₀ * a₀ * n_kit := by ring
        _ ≤ M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀) * n_kit := by gcongr; omega
    split_ifs
    · have : M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀ + 1) * n_kit =
          M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀) * n_kit + M_mult * Pool.denom J₀ Z₀ * n_kit := by ring
      omega
    · have : M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀) * n_kit ≤
          M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀ + 1) * n_kit :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      omega
  | inr t_i =>
    dsimp only [poolKit_fullExtent, Pool.depths, Context.layers, Pool.orders, Sum.elim_inr]
    have hmult : Carry.multiplicity T_kit t_i.val ≤ M_mult :=
      (Finset.single_le_sum (f := fun j : ↥T_kit => Carry.multiplicity T_kit j.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t_i)).trans (Nat.le_add_left _ _)
    have hmain : n_kit * (Carry.multiplicity T_kit t_i.val * (Pool.denom J₀ Z₀ * b₀)) ≤
        M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀) * n_kit := by
      calc n_kit * (Carry.multiplicity T_kit t_i.val * (Pool.denom J₀ Z₀ * b₀))
          = Carry.multiplicity T_kit t_i.val * Pool.denom J₀ Z₀ * b₀ * n_kit := by ring
        _ ≤ M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀) * n_kit := by gcongr; omega
    split_ifs
    · have : M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀ + 1) * n_kit =
          M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀) * n_kit + M_mult * Pool.denom J₀ Z₀ * n_kit := by ring
      omega
    · have : M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀) * n_kit ≤
          M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀ + 1) * n_kit :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      omega

theorem cirFallSum_constFactory_tight {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X Z₀ d₀ n_kit d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r : Pool.Kit T_kit v_kit (Bool × Cell X) Z₀ n_kit d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T_kit) (hz : Z₀ + 1 = 2 ^ d₀) (η H_f ℓ_f t : ℝ)
    (hN : Narrow η (maxDepth (Bool × Cell X) Z₀ d₀)) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f) (ht : 0 ≤ t)
    {E_max : ℝ} (hE_nn : 0 ≤ E_max)
    (hE : (poolKit_fullExtent r a₀ b₀ i : ℝ) ≤ E_max) :
    let F₀ := constFactory E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
    let J := partsJ X Z₀ d₀ η hz hN
    cirFallSum r a₀ b₀ i t (F₀.D PUnit.unit) ≤
      J.mass * ((Fintype.card (Parts X Z₀) : ℝ) * levelTop t (partsDepthBound X Z₀) *
        kitFieldCardBound T_kit v_kit * (2 * E_max * (10 * η) + Real.sqrt (2 * E_max))) := by
  intro F₀ J
  have hω_pos : 0 ≤ J.mass := by dsimp [J]; rw [partsJ_mass]; positivity
  have hη_nn : 0 ≤ η := hN.pos.le
  have haux := cirFallSum_le_aux r a₀ b₀ i t J.mass η hω_pos hη_nn ht (F₀.D PUnit.unit)
    (fun a hae => by rw [a.omega_eq]; dsimp [J]; rw [partsJ_mass]; gcongr; exact a.pos.le) le_rfl
  have hgc : (gateCount (F₀.D PUnit.unit) : ℝ) ≤ (Fintype.card (Parts X Z₀) : ℝ) := by
    exact_mod_cast constFactory_gateCount_le E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
  have hdp : levelTop t (circuitMaxDepth (F₀.D PUnit.unit)) ≤ levelTop t (partsDepthBound X Z₀) := by
    unfold levelTop
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (constFactory_depth_le E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ)) ht
  have hfd := kitFieldCardBound_spec r i
  have hfield_nn : 0 ≤ Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) := by
    have _ := Local.finite (r.ctx.v i)
    rw [Local.card]
    exact Real.log_nonneg (by exact_mod_cast one_le_pow₀ (r.ctx.v i).resPrime.property.pos)
  have hkf_nn : 0 ≤ kitFieldCardBound T_kit v_kit := hfield_nn.trans hfd
  have hlt_nn : 0 ≤ levelTop t (circuitMaxDepth (F₀.D PUnit.unit)) := by unfold levelTop; positivity
  have hlt2_nn : 0 ≤ levelTop t (partsDepthBound X Z₀) := by unfold levelTop; positivity
  refine haux.trans ?_
  calc (gateCount (F₀.D PUnit.unit) : ℝ) *
        (levelTop t (circuitMaxDepth (F₀.D PUnit.unit)) * J.mass *
          Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) *
          (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ) * (10 * η) +
            Real.sqrt (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ))))
      ≤ (Fintype.card (Parts X Z₀) : ℝ) *
          (levelTop t (partsDepthBound X Z₀) * J.mass * kitFieldCardBound T_kit v_kit *
            (2 * E_max * (10 * η) + Real.sqrt (2 * E_max))) := by gcongr
    _ = J.mass * ((Fintype.card (Parts X Z₀) : ℝ) * levelTop t (partsDepthBound X Z₀) *
          kitFieldCardBound T_kit v_kit * (2 * E_max * (10 * η) + Real.sqrt (2 * E_max))) := by ring

theorem kitFieldCardBound_le_of_log_v {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (T_kit : Finset (FinPlace E)) (v_kit : FinPlace E) (hvf : v_kit.f = 1) :
    kitFieldCardBound T_kit v_kit ≤
      (Module.finrank ℚ E : ℝ) * Real.log (v_kit.resPrime.val : ℝ) +
        ∑ t_i : ↥T_kit, Real.log (Nat.card (Local.FieldAt t_i.val)) := by
  unfold kitFieldCardBound
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun _ _ => rfl))
  have hterm : ∀ g : Gal(E/ℚ),
      Real.log (Nat.card (Local.FieldAt (Pool.label v_kit T_kit (.inl g)))) =
        Real.log (v_kit.resPrime.val : ℝ) := by
    intro g
    have _ := Local.finite (g⁻¹ • v_kit)
    change Real.log (Nat.card (Local.FieldAt (g⁻¹ • v_kit))) = _
    rw [Local.card]
    simp [FinPlace.f_smul, hvf]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

theorem discount_piece12 (w : ℕ) (D₀ : ℝ) (u : Fin w) :
    discount w D₀ ((u.castAdd w).castAdd (w + w)) = 0 := by
  change discount w D₀ (finSumFinEquiv (.inl (finSumFinEquiv (.inl u)))) = 0
  simp [discount, D5.transport, jointSizes]

theorem discount_piece3 (w : ℕ) (D₀ : ℝ) (u : Fin w) :
    discount w D₀ ((Fin.natAdd w u).castAdd (w + w)) = -D₀ := by
  change discount w D₀ (finSumFinEquiv (.inl (finSumFinEquiv (.inr u)))) = -D₀
  simp [discount, D5.transport, jointSizes]

theorem discount_piece4 (w : ℕ) (D₀ : ℝ) (v : Fin (w + w)) :
    discount w D₀ (Fin.natAdd (w + w) v) = 0 := by
  change discount w D₀ (finSumFinEquiv (.inr v)) = 0
  simp [discount, D5.transport]

theorem discount_zero (w : ℕ) [NeZero w] (D₀ : ℝ) :
    discount w D₀ ⟨0, by have := NeZero.pos w; omega⟩ = 0 :=
  discount_piece12 w D₀ ⟨0, NeZero.pos w⟩

theorem discount_cases (w : ℕ) (D₀ : ℝ) (j : Fin ((w + w) + (w + w))) :
    discount w D₀ j = 0 ∨ discount w D₀ j = -D₀ := by
  obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := w + w) (n := w + w)).surjective j
  rcases x with a | b
  · obtain ⟨y, rfl⟩ := (finSumFinEquiv (m := w) (n := w)).surjective a
    rcases y with u | u
    · left; exact discount_piece12 w D₀ u
    · right; exact discount_piece3 w D₀ u
  · left; exact discount_piece4 w D₀ b

theorem discount_bounds (w : ℕ) {D₀ : ℝ} (hD₀ : 0 ≤ D₀) (j : Fin ((w + w) + (w + w))) :
    -D₀ ≤ discount w D₀ j ∧ discount w D₀ j ≤ 0 := by
  rcases discount_cases w D₀ j with h | h <;> rw [h] <;> constructor <;> linarith

theorem sum_discount_left (w : ℕ) (D₀ : ℝ) :
    (∑ i : Fin (w + w), discount w D₀ (i.castAdd (w + w))) = -((w : ℝ) * D₀) := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := w) (n := w)), Fintype.sum_sum_type]
  have h1 : ∀ u : Fin w, discount w D₀ ((finSumFinEquiv (.inl u)).castAdd (w + w)) = 0 :=
    discount_piece12 w D₀
  have h2 : ∀ u : Fin w, discount w D₀ ((finSumFinEquiv (.inr u)).castAdd (w + w)) = -D₀ :=
    discount_piece3 w D₀
  simp only [h1, h2, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem expect_discount (w : ℕ) [NeZero w] (D₀ : ℝ) :
    (𝔼 j : Fin ((w + w) + (w + w)), discount w D₀ j) = -(D₀ / 4) := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin,
    ← Equiv.sum_comp (finSumFinEquiv (m := w + w) (n := w + w)), Fintype.sum_sum_type]
  have h1 : (∑ i : Fin (w + w), discount w D₀ (finSumFinEquiv (.inl i))) = -((w : ℝ) * D₀) :=
    sum_discount_left w D₀
  have h2 : (∑ i : Fin (w + w), discount w D₀ (finSumFinEquiv (.inr i))) = 0 := by
    simp only [finSumFinEquiv_apply_right, discount_piece4, Finset.sum_const_zero]
  rw [h1, h2, add_zero]
  have hw : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne w)
  push_cast
  field_simp [hw]
  ring

/-- Exact zero-rounding identity for `coordA` when `D₀ = K_D * step_v` and `W_shift = K_shift * step_v`. -/
def isReserveCoord {w : ℕ} (j : Fin ((w + w) + (w + w))) : Bool :=
  match (finSumFinEquiv (m := w + w) (n := w + w)).symm j with
  | .inl a =>
    match (finSumFinEquiv (m := w) (n := w)).symm a with
    | .inr _ => true
    | .inl _ => false
  | .inr _ => false

theorem coordA_exact_nat {G w : ℕ} (denom p_v K_D K_shift : ℕ)
    (hden : 0 < denom) (hlog : 0 < Real.log (p_v : ℝ))
    (q : Fin G → Fin ((w + w) + (w + w))) :
    let step_v := (denom : ℝ) * Real.log (p_v : ℝ)
    let D₀ := (K_D : ℝ) * step_v
    coordA denom p_v D₀ ((K_shift : ℝ) * step_v) (fun _ => discount w D₀) q =
      1 + ((∑ r : Fin G, if isReserveCoord (q r) then 0 else K_D) + K_shift) := by
  intro step_v D₀
  have hstep : 0 < step_v := mul_pos (Nat.cast_pos.mpr hden) hlog
  have hpt : ∀ j : Fin ((w + w) + (w + w)),
      discount w D₀ j + D₀ = ((if isReserveCoord j then 0 else K_D : ℕ) : ℝ) * step_v := by
    intro j
    obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := w + w) (n := w + w)).surjective j
    rcases x with a | b
    · obtain ⟨y, rfl⟩ := (finSumFinEquiv (m := w) (n := w)).surjective a
      rcases y with u | u
      · have hd := discount_piece12 w D₀ u
        have hr : isReserveCoord ((u.castAdd w).castAdd (w + w)) = false := by
          change isReserveCoord (finSumFinEquiv (.inl (finSumFinEquiv (.inl u)))) = false
          simp [isReserveCoord]
        change discount w D₀ ((u.castAdd w).castAdd (w + w)) + D₀ =
          ((if isReserveCoord ((u.castAdd w).castAdd (w + w)) then 0 else K_D : ℕ) : ℝ) * step_v
        rw [hd, zero_add, hr]; simp [D₀]
      · have hd := discount_piece3 w D₀ u
        have hr : isReserveCoord ((Fin.natAdd w u).castAdd (w + w)) = true := by
          change isReserveCoord (finSumFinEquiv (.inl (finSumFinEquiv (.inr u)))) = true
          simp [isReserveCoord]
        change discount w D₀ ((Fin.natAdd w u).castAdd (w + w)) + D₀ =
          ((if isReserveCoord ((Fin.natAdd w u).castAdd (w + w)) then 0 else K_D : ℕ) : ℝ) * step_v
        rw [hd, neg_add_cancel, hr]; simp
    · have hd := discount_piece4 w D₀ b
      have hr : isReserveCoord (Fin.natAdd (w + w) b) = false := by
        change isReserveCoord (finSumFinEquiv (.inr b)) = false
        simp [isReserveCoord]
      change discount w D₀ (Fin.natAdd (w + w) b) + D₀ =
        ((if isReserveCoord (Fin.natAdd (w + w) b) then 0 else K_D : ℕ) : ℝ) * step_v
      rw [hd, zero_add, hr]; simp [D₀]
  unfold coordA
  have hnum : ((∑ r : Fin G, (discount w D₀ (q r) + D₀)) + (K_shift : ℝ) * step_v) / step_v =
      (((∑ r : Fin G, if isReserveCoord (q r) then 0 else K_D) + K_shift : ℕ) : ℝ) := by
    simp_rw [hpt, ← Finset.sum_mul, ← add_mul, mul_div_cancel_right₀ _ hstep.ne']
    push_cast
    rfl
  change 1 + Nat.floor (((∑ r, (discount w D₀ (q r) + D₀)) + (K_shift : ℝ) * step_v) / step_v) = _
  rw [hnum, Nat.floor_natCast]

theorem coordA_exact_amount {E J₀ : Type} [Field E] [NumberField E] [Fintype J₀]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {Z₀ n_kit d_kit G w b_min K_D K_shift : ℕ}
    (hlog : 0 < Real.log (v_kit.resPrime.val : ℝ))
    (q : Fin G → Fin ((w + w) + (w + w))) :
    let denom_val := Pool.denom J₀ Z₀
    let step_v := (denom_val : ℝ) * Real.log (v_kit.resPrime.val : ℝ)
    let D₀ := (K_D : ℝ) * step_v
    let a₀ := coordA denom_val v_kit.resPrime.val D₀ ((K_shift : ℝ) * step_v) (fun _ => discount w D₀)
    let b₀ := coordB (G := G) (r₄ := (w + w) + (w + w)) b_min
    let W_0 := (1 + (K_shift : ℝ) + (G : ℝ) * (K_D : ℝ)) * step_v +
      (denom_val * b_min : ℝ) * Real.log (Carry.support T_kit : ℝ) +
      Shear.unitWidth n_kit (denom_val * d_kit) v_kit.resPrime.val
    Pool.amount v_kit T_kit n_kit (denom_val * d_kit) (denom_val * a₀ q) (denom_val * b₀ q) =
      W_0 + ∑ r : Fin G, discount w D₀ (q r) := by
  intro denom_val step_v D₀ a₀ b₀ W_0
  have hden_pos : 0 < denom_val := denom_pos' (J₀ := J₀) Z₀
  have hpv_pos : (0 : ℝ) < (v_kit.resPrime.val : ℝ) := by exact_mod_cast v_kit.resPrime.property.pos
  have hsup_pos : (0 : ℝ) < (Carry.support T_kit : ℝ) := by exact_mod_cast Carry.support_pos T_kit
  have ha_nat := coordA_exact_nat (G := G) (w := w) denom_val v_kit.resPrime.val K_D K_shift
    hden_pos hlog q
  have hpt : ∀ r : Fin G,
      ((if isReserveCoord (q r) then 0 else K_D : ℕ) : ℝ) * step_v = discount w D₀ (q r) + D₀ := by
    intro r
    obtain ⟨x, hx⟩ := (finSumFinEquiv (m := w + w) (n := w + w)).surjective (q r)
    rw [← hx]
    rcases x with a | b
    · obtain ⟨y, rfl⟩ := (finSumFinEquiv (m := w) (n := w)).surjective a
      rcases y with u | u
      · have hd := discount_piece12 w D₀ u
        have hr : isReserveCoord ((u.castAdd w).castAdd (w + w)) = false := by
          change isReserveCoord (finSumFinEquiv (.inl (finSumFinEquiv (.inl u)))) = false
          simp [isReserveCoord]
        change ((if isReserveCoord ((u.castAdd w).castAdd (w + w)) then 0 else K_D : ℕ) : ℝ) * step_v =
          discount w D₀ ((u.castAdd w).castAdd (w + w)) + D₀
        rw [hd, hr]; simp [D₀]
      · have hd := discount_piece3 w D₀ u
        have hr : isReserveCoord ((Fin.natAdd w u).castAdd (w + w)) = true := by
          change isReserveCoord (finSumFinEquiv (.inl (finSumFinEquiv (.inr u)))) = true
          simp [isReserveCoord]
        change ((if isReserveCoord ((Fin.natAdd w u).castAdd (w + w)) then 0 else K_D : ℕ) : ℝ) * step_v =
          discount w D₀ ((Fin.natAdd w u).castAdd (w + w)) + D₀
        rw [hd, hr]; simp
    · have hd := discount_piece4 w D₀ b
      have hr : isReserveCoord (Fin.natAdd (w + w) b) = false := by
        change isReserveCoord (finSumFinEquiv (.inr b)) = false
        simp [isReserveCoord]
      change ((if isReserveCoord (Fin.natAdd (w + w) b) then 0 else K_D : ℕ) : ℝ) * step_v =
        discount w D₀ (Fin.natAdd (w + w) b) + D₀
      rw [hd, hr]; simp [D₀]
  have ham : Pool.amount v_kit T_kit n_kit (denom_val * d_kit) (denom_val * a₀ q) (denom_val * b₀ q) =
      (a₀ q : ℝ) * step_v + (denom_val * b_min : ℝ) * Real.log (Carry.support T_kit : ℝ) +
        Shear.unitWidth n_kit (denom_val * d_kit) v_kit.resPrime.val := by
    rw [Pool.amount, Pool.modulus, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (pow_ne_zero _ hpv_pos.ne') (pow_ne_zero _ hsup_pos.ne'),
      Real.log_pow, Real.log_pow]
    dsimp only [b₀, coordB, step_v]
    push_cast
    ring
  rw [ham]
  have ha_real : (a₀ q : ℝ) * step_v =
      (1 + (K_shift : ℝ) + (G : ℝ) * (K_D : ℝ)) * step_v + ∑ r : Fin G, discount w D₀ (q r) := by
    have ha_c : a₀ q = 1 + ((∑ r : Fin G, if isReserveCoord (q r) then 0 else K_D) + K_shift) := ha_nat
    rw [ha_c, Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_one, add_mul, add_mul, Finset.sum_mul]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [D₀]
    ring
  rw [ha_real]
  dsimp only [W_0]
  ring

theorem markedFill_slope_eq_exact {E J_sym σ : Type} [Field E] [NumberField E]
    [Fintype J_sym] [DecidableEq J_sym] [IsGalois ℚ E]
    {X Z M G n_coord f₁ : ℕ} [NeZero M] [NeZero (rkCard J_sym n_coord)]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ j, LeafData hζ t X Z (V j) (fee j)}
    (A : Arrangement hζ V U fee D_leaf)
    (e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym))
    (D₀ W_0 : ℝ) (J₀ : Grid G σ t)
    (shift_fill : Fin G × Fin f₁ → ℕ) (band_fill : Fin G × Fin f₁ → Band)
    (τ_fill : Fin G × Fin f₁ → Gal(E/ℚ))
    (hbound : ∀ x, band_fill x ≤ J₀.cover)
    (hsep : (Set.univ : Set (β_fill G σ f₁)).Pairwise fun k l =>
      Disjoint ((Sum.elim J₀.band band_fill k : Band) : Set ℝ)
        ((Sum.elim J₀.band band_fill l : Band) : Set ℝ)) :
    let Cf := markedFill A e_rk D₀ J₀ shift_fill band_fill τ_fill hbound hsep
      (fun _ => Real.exp W_0) (fun _ => Real.exp_pos _)
    haveI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
    (∀ r : Fin G, Cf.baseRate r = (Module.finrank ℚ E : ℝ) * (-(D₀ / 4))) ∧
    (∀ m_val : ℕ, Cf.slope m_val =
      (Module.finrank ℚ E : ℝ) * (W_0 - Real.log (m_val : ℝ) - (G : ℝ) * (D₀ / 4))) ∧
    (Cf.slope 1 =
      (𝔼 q : Fin G → Fin (r₄Card J_sym n_coord),
        (Module.finrank ℚ E : ℝ) * (W_0 + ∑ r : Fin G, discount (rkCard J_sym n_coord) D₀ (q r)))) := by
  intro Cf
  letI : NeZero (r₄Card J_sym n_coord) := neZero_r₄Card
  have hbr : ∀ r : Fin G, Cf.baseRate r = (Module.finrank ℚ E : ℝ) * (-(D₀ / 4)) := by
    intro r
    unfold Menu.baseRate
    change (𝔼 j : Fin (r₄Card J_sym n_coord), ∑ _τ : E →+* ℂ, discount (rkCard J_sym n_coord) D₀ j) = _
    simp only [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
      ← Finset.mul_expect, expect_discount]
  have hsl : ∀ m_val : ℕ, Cf.slope m_val =
      (Module.finrank ℚ E : ℝ) * (W_0 - Real.log (m_val : ℝ) - (G : ℝ) * (D₀ / 4)) := by
    intro m_val
    unfold Menu.slope
    simp_rw [hbr]
    change (∑ _τ : E →+* ℂ, (Real.log (Real.exp W_0) - Real.log (m_val : ℝ))) + _ = _
    simp only [Real.log_exp, Finset.sum_const, Finset.card_univ, Embeddings.card,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨hbr, hsl, ?_⟩
  rw [hsl 1, Nat.cast_one, Real.log_one, sub_zero, ← Finset.mul_expect,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  rw [expect_sum_comm]
  have hcoord : ∀ r : Fin G,
      (𝔼 q : Fin G → Fin (r₄Card J_sym n_coord), discount (rkCard J_sym n_coord) D₀ (q r)) = -(D₀ / 4) :=
    fun r => (coord_average (m := fun _ : Fin G => r₄Card J_sym n_coord) r _).trans (expect_discount _ D₀)
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem expect_otherWords_sum {G n : ℕ} [NeZero n] (p : Fin G) (u₀ : Fin n) (f : Fin n → ℝ)
    (hf0 : f u₀ = 0) :
    (𝔼 w : OtherWords (m := fun _ : Fin G => n) p u₀, ∑ r : Fin G, f (w.1 r)) =
      ((G : ℝ) - 1) * (𝔼 j : Fin n, f j) := by
  let S := (Finset.univ : Finset (Fin G)).erase p
  have heq : ∀ w : OtherWords (m := fun _ : Fin G => n) p u₀,
      (∑ r : Fin G, f (w.1 r)) = ∑ r : ↥S, f (w.1 r.1) := by
    intro w
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p), w.2, hf0, add_zero]
    exact (Finset.sum_coe_sort S (fun r => f (w.1 r))).symm
  simp_rw [heq]
  rw [expect_sum_comm]
  let e : OtherWords (m := fun _ : Fin G => n) p u₀ ≃ (↥S → Fin n) :=
    { toFun := fun g r => g.1 r.1
      invFun := fun v => ⟨fun r => if hr : r = p then u₀ else v ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩, by simp⟩
      left_inv := fun g => Subtype.ext (funext fun r => by
        by_cases hr : r = p
        · subst hr; simp [g.2]
        · simp [hr])
      right_inv := fun v => funext fun r => by simp [(Finset.mem_erase.mp r.2).1] }
  have hpt : ∀ r : ↥S, (𝔼 w : OtherWords (m := fun _ : Fin G => n) p u₀, f (w.1 r.1)) = 𝔼 j : Fin n, f j := by
    intro r
    exact (Fintype.expect_equiv e _ (fun v => f (v r)) (fun _ => rfl)).trans
      (coord_average (m := fun _ : ↥S => n) r f)
  simp only [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hcard : S.card = G - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ p)]
  rw [hcard, Nat.cast_sub (Nat.zero_lt_of_lt p.isLt)]
  simp

theorem convex_secant_bound {φ : ℝ → ℝ} {A K z : ℝ} (hA : 0 < A) (hK : 0 ≤ K)
    (hconv : ConvexOn ℝ (Set.Icc (-A) A) φ) (h0 : φ 0 = 0)
    (hpos : |φ A| ≤ K) (hneg : |φ (-A)| ≤ K) (hz : z ∈ Set.Icc 0 A) :
    |φ z| ≤ (z / A) * K := by
  have hmem0 : (0 : ℝ) ∈ Set.Icc (-A) A := ⟨by linarith, hA.le⟩
  have hmemA : A ∈ Set.Icc (-A) A := ⟨by linarith, le_rfl⟩
  have hmemNA : -A ∈ Set.Icc (-A) A := ⟨le_rfl, by linarith⟩
  have hmemz : z ∈ Set.Icc (-A) A := ⟨by linarith [hz.1], hz.2⟩
  have hub : φ z ≤ (z / A) * K := by
    have ht1 : 0 ≤ 1 - z / A := sub_nonneg.mpr ((div_le_one hA).mpr hz.2)
    have ht2 : 0 ≤ z / A := div_nonneg hz.1 hA.le
    have hc := hconv.2 hmem0 hmemA ht1 ht2 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hA.ne', h0] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans hpos) ht2)
  have hlb : -((z / A) * K) ≤ φ z := by
    have hAz : 0 < A + z := by linarith [hz.1]
    have ht1 : 0 ≤ A / (A + z) := div_nonneg hA.le hAz.le
    have ht2 : 0 ≤ z / (A + z) := div_nonneg hz.1 hAz.le
    have hc := hconv.2 hmemz hmemNA ht1 ht2 (by field_simp [hAz.ne'])
    have hcomb : A / (A + z) * z + z / (A + z) * -A = 0 := by field_simp [hAz.ne']; ring
    simp only [smul_eq_mul, hcomb, h0] at hc
    have hmul := mul_le_mul_of_nonneg_left hc (div_nonneg hAz.le hA.le)
    rw [mul_zero, mul_add] at hmul
    have h1 : (A + z) / A * (A / (A + z) * φ z) = φ z := by field_simp [hA.ne', hAz.ne']
    have h2 : (A + z) / A * (z / (A + z) * φ (-A)) = (z / A) * φ (-A) := by
      field_simp [hA.ne', hAz.ne']
    rw [h1, h2] at hmul
    have h3 : (z / A) * φ (-A) ≤ (z / A) * K :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hneg) (div_nonneg hz.1 hA.le)
    linarith
  exact abs_le.mpr ⟨hlb, hub⟩

theorem invCap_pos (K : Type) [Field K] [NumberField K] (n : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    0 < invCap K n B := by
  unfold invCap Reverse.ceilingDet
  have hc : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  positivity

theorem invCap_mono_mul (K : Type) [Field K] [NumberField K] {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    {B : ℝ} (hB : 1 ≤ B) :
    invCap K n₁ B * (n₁ : ℝ) ≤ invCap K n₂ B * (n₂ : ℝ) := by
  refine mul_le_mul ?_ (Nat.cast_le.mpr hn) (Nat.cast_nonneg _) (invCap_pos K n₂ hB).le
  unfold invCap Reverse.ceilingDet
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul ?_ ?_ (by positivity) (Nat.cast_nonneg _)) _
  · simp only [Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast Nat.factorial_le hn
  · simp only [Fintype.card_fin]
    exact pow_le_pow_right₀ hB hn

theorem invCap_log_le (K : Type) [Field K] [NumberField K] (n : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    Real.log (invCap K n B) ≤
      (Module.finrank ℚ K : ℝ) * (Real.log (Nat.factorial n : ℝ) + (n : ℝ) * Real.log B) := by
  unfold invCap Reverse.ceilingDet
  rw [Real.log_pow, Fintype.card_perm, Fintype.card_fin,
    Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (pow_ne_zero _ (lt_of_lt_of_le zero_lt_one hB).ne'),
    Real.log_pow]

theorem log_one_add_le_log_two_add {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) :
    Real.log (x + y) ≤ Real.log x + y := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [show x + y = x * (1 + y / x) by field_simp [hx0.ne'],
    Real.log_mul hx0.ne' (by positivity)]
  have h1 : Real.log (1 + y / x) ≤ y / x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + y / x by positivity); linarith
  have h2 : y / x ≤ y := div_le_self hy hx
  linarith

theorem varUMod_coprime_of_lt {E J₀ : Type} [Field E] [NumberField E] [Fintype J₀]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {Z₀ n_kit d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit J₀ Z₀ n_kit d_kit C_kit ε_kit)
    {Q' : Type} (a₀ b₀ : Q' → ℕ) (q : Q') (u : Fin n_kit)
    {p_q : Nat.Primes} (hv : v_kit.resPrime.val < p_q.val) (hT : Carry.support T_kit < p_q.val) :
    p_q.val.Coprime (varUMod r_kit a₀ b₀ q u) := by
  have hv_cop : p_q.val.Coprime v_kit.resPrime.val :=
    (Nat.coprime_primes p_q.property v_kit.resPrime.property).mpr (ne_of_gt hv)
  have hT_cop : p_q.val.Coprime (Carry.support T_kit) := by
    refine p_q.property.coprime_iff_not_dvd.mpr fun hd => ?_
    exact (Nat.le_of_dvd (Carry.support_pos T_kit) hd).not_gt hT
  dsimp only [varUMod, multiLeaf_uMod, Pool.widths, Context.width, Pool.modulus]
  refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (hv_cop.pow_right _) (hT_cop.pow_right _)) ?_
  split_ifs
  · exact hv_cop
  · exact Nat.coprime_one_right _

theorem maxCredit_markedFill_le {E J_sym : Type} [Field E] [NumberField E]
    [Fintype J_sym] [DecidableEq J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ j, LeafData hζ t_mesh X Z (V j) (fee j)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
    (P : GridPassEnv B) (D₀ : ℝ) (r_menu : (E →+* ℂ) → ℝ) (hr_menu : ∀ τ, 0 < r_menu τ)
    {R_p : ℝ} (hRp : ordinary B.p (Fin.last (Fintype.card J_sym)) ≤ R_p) (q : Fin G) :
    let Cf := markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
      (GridPassEnv.tauFill (B := B)) P.bandFill_bound P.bandFill_sep r_menu hr_menu
    Cf.maxCredit q ≤
      (Cf.N : ℝ) * ((m₁ : ℝ) * (Fintype.card Gal(E/ℚ) : ℝ) * meshMaxVol A +
        (Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) : ℝ) * R_p) := by
  intro Cf
  unfold Menu.maxCredit
  have hdisj : Disjoint (P.J₀.U.image (Sum.inl : Fin G × Fin m₁ → β_fill G (Fin m₁) (fillerCount A B.a_yg)))
      (Finset.univ.image (Sum.inr : Fin G × Fin (fillerCount A B.a_yg) → β_fill G (Fin m₁) (fillerCount A B.a_yg))) :=
    Finset.disjoint_left.mpr fun x hx hy => by
      rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨_, _, h⟩; cases h
  have hun : Cf.R.U = P.J₀.U.image Sum.inl ∪ Finset.univ.image Sum.inr := by
    ext x; simp [Cf, markedFill]
  rw [hun, Finset.sum_union hdisj]
  have h1 : (∑ u ∈ P.J₀.U.image Sum.inl,
      if Cf.R.pos u = q then ∑ a ∈ Cf.R.slots u, (Cf.N : ℝ) * (Cf.R.D u a).len else 0) ≤
      (Cf.N : ℝ) * ((m₁ : ℝ) * (Fintype.card Gal(E/ℚ) : ℝ) * meshMaxVol A) := by
    rw [P.hJ_U, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h), Fintype.sum_prod_type]
    have hpt : ∀ u : Fin G × Fin m₁,
        (if Cf.R.pos (.inl u) = q then ∑ a ∈ Cf.R.slots (.inl u), (Cf.N : ℝ) * (Cf.R.D (.inl u) a).len else 0) =
        if u.1 = q then (Cf.N : ℝ) * ((Fintype.card Gal(E/ℚ) : ℝ) * meshMaxVol A) else 0 := by
      rintro ⟨r, z⟩
      change (if r = q then _ else 0) = _
      split_ifs
      · change (∑ a ∈ Finset.univ.image (Sum.inl : Gal(E/ℚ) × ↥A.m.s → α_fill E A.m),
          (Cf.N : ℝ) * (Cf.R.D (.inl (r, z)) a).len) = _
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
        have hlen : ∀ a : Gal(E/ℚ) × ↥A.m.s,
            (Cf.N : ℝ) * (Cf.R.D (.inl (r, z)) (.inl a)).len = (Cf.N : ℝ) * (A.m.band a.2).len :=
          fun a => congrArg ((Cf.N : ℝ) * ·) (Band.len_scale (A.m.band a.2) _ (P.J₀.band (r, z)).pos)
        simp_rw [hlen, ← Finset.mul_sum, Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, meshMaxVol]
      · rfl
    simp_rw [hpt]
    rw [← Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have h2 : (∑ u ∈ Finset.univ.image Sum.inr,
      if Cf.R.pos u = q then ∑ a ∈ Cf.R.slots u, (Cf.N : ℝ) * (Cf.R.D u a).len else 0) ≤
      (Cf.N : ℝ) * ((Fintype.card (Parts X Z) * Fintype.card Gal(E/ℚ) : ℝ) * R_p) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h), Fintype.sum_prod_type]
    have hpt : ∀ r : Fin G, ∀ idx : Fin (fillerCount A B.a_yg),
        (if Cf.R.pos (.inr (r, idx)) = q then
          ∑ a ∈ Cf.R.slots (.inr (r, idx)), (Cf.N : ℝ) * (Cf.R.D (.inr (r, idx)) a).len else 0) =
        if r = q then (Cf.N : ℝ) * fillerWidth A B.a_yg B.hr_ord B.hT idx else 0 := by
      intro r idx
      change (if r = q then _ else 0) = _
      split_ifs
      · change (∑ a ∈ ({Sum.inr PUnit.unit} : Finset _), (Cf.N : ℝ) * (P.bandFill (r, idx)).len) = _
        rw [Finset.sum_singleton, P.hY_len r idx]
      · rfl
    simp_rw [hpt]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      sum_fillerWidth_eq A B.a_yg B.hr_ord B.hT]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hle : ∀ (y : Parts X Z) (g : Gal(E/ℚ)),
        ordinary B.p (Fin.last (Fintype.card J_sym)) - symVol A y g (Fin.last (Fintype.card J_sym)) ≤ R_p :=
      fun y g => by linarith [symVol_nonneg A y g (Fin.last (Fintype.card J_sym))]
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun g _ => hle y g).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  exact (add_le_add h1 h2).trans_eq (by ring)

end Helpers

end
end Erdos137.FinalPlan
