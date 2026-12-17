import UpFinalPlanGrid
import UpFinalPlanPi
import UpFinalPlanSetup
import UpFinalOpenVar
import UpFinalFillMenu
import UpJetRateEmission
import ScalarFrameCarryLower

/-!
# Play-Factor Bounds, Norm/Cost Estimates, `RawPacketShift`, `LowerStart`, and `Endpoints`

This module discharges Sections 5–6 for `UpFinalPlanGrid.GridPassEnv.jointPasses`:
1. `playFactor` rational-integer identity (`jointPasses_playFactor_eq`) and the exact
   log-credit bound `sum_log_jointFactor_le_credit` (`∑ y, log |Π_{r,y}| ≤ Cf.credit / d_E`).
2. `playErr` and `coordSeq` norm bounds (`coordSeq_norm_le`), `growth`/`increase`/`markerCount`
   bounds, `detTapeFleet` emission (`detTapeFleet_emission`), and the concrete
   `RawPacketShift (markedFill ...) k (globalPackets ...)` construction
   (`globalPackets_rawPacketShift`).
3. `Grouping` alignment between `globalPackets ... (fun _ => none)` and
   `UpFinalOpenVar.multiLeaf_var_page` (`multiLeaf_var_page_grouping`), yielding
   `globalPackets_empty_lowerStart` without `Factory.run`.
4. `output_quote_multiLeafFactory_le`, `globalPackets_step_cost_le` (`hstep` for
   `polar_select_global_fill_shift`), and `globalPackets_endpoints_of_multiLeaf` (`ends`).
-/

namespace Erdos137.FinalPlan

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.Price Erdos137.Price.D5
open Erdos137.Relative

open scoped Classical BigOperators Topology

noncomputable section
set_option autoImplicit false

/-! ## Section 1: `playFactor` Rational-Integer Multiplier and Log-Credit Bound -/

section PlayFactorAndCredit

variable {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
  [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
  {V U : J_sym → Actual E} {fee : J_sym → ℝ}
  {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
  {A : Arrangement hζ V U fee D_leaf} {n_coord G m₁ n_kit : ℕ}
  {C_alloc C₀ : ℝ} {D_alloc : ℕ} {T_supp : Finset (FinPlace E)}
  (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)

/-- Archimedean conjugate norm bound recovered from `cycles` inside `B.cycData`. -/
theorem GridAllocBase.cycData_norm (y : Parts X Z) (g : Gal(E/ℚ))
    (j : Fin (Fintype.card J_sym)) (i : Fin ((B.a_yg y g).n j))
    (δ : Gal(E/ℚ)) (τ : E →+* ℂ) :
    ‖τ ((((B.cycData y g j i).2.1 δ).factor : 𝓞 E) : E)‖ ≤
      Real.exp (Real.log ((B.a_yg y g).p j i).val / (Module.finrank ℚ E : ℝ) + C_alloc) := by
  have h := (cycles ((B.a_yg y g).valid j i).2.1 g).choose_spec.choose_spec.choose_spec
  exact (h.2.2 δ).2.2.2.2.2 τ

variable {B} (P : GridPassEnv B)

theorem GridPassEnv.step1PassAt_s_factor_bound (r : Fin G) (idx : Fin (fillerCount A B.a_yg))
    (hgrp : 0 < fillerGrp A B.a_yg idx) {j_f : Fin (Fintype.card J_sym)}
    {y' : Parts X Z} {g' : Gal(E/ℚ)} {i : Fin ((B.a_yg y' g').n j_f)}
    {d : Fin (Module.finrank ℚ E)}
    (heq : (eFiller A B.a_yg).symm idx = ⟨j_f.succ, y', g', (i, d)⟩)
    (y : Parts X Z) (i_k : Fin n_kit) :
    ((P.step1PassAt r idx hgrp).s (y, i_k)).factor =
      if y = y' then ((B.cycData y' g' j_f i).2.1 (galEquiv E d)).factor else 1 :=
  P.step1PassAt_s_factor r idx hgrp heq y i_k

theorem GridPassEnv.step2Pass_s_factor [Nonempty (Parts X Z)] (r : Fin G) (z : Fin m₁)
    (s : Fin (Fintype.card J_sym + 1)) (p_pos : Parts X Z × Fin n_kit) :
    ((P.step2Pass r z s).s p_pos).factor = ((B.p (some s)).val : 𝓞 E) := by
  change ((B.step2Place s).resPrime.val : 𝓞 E) = _
  rw [(B.step2Place_spec s).1]

theorem playFactor_eq_prod_map {K ι P_t Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p_fn : Q → P_t → Fin n → ι}
    (ds : List (Pass K ι p_fn t)) (j : ι) :
    playFactor ds j = (ds.map fun u => (u.s j).factor).prod := by
  induction ds with
  | nil => simp [playFactor]
  | cons a ds ih =>
    rw [playFactor_cons, List.map_cons, List.prod_cons, ih, mul_comm]

private theorem list_map_prod_eq_finset {α M₀ : Type} [CommMonoid M₀] [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (g : α → M₀) :
    (L.map g).prod = ∏ x ∈ L.toFinset, g x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hndL⟩ := List.nodup_cons.mp hnd
    have ha' : a ∉ L.toFinset := by simpa using ha
    rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert ha', ih hndL]

private theorem list_map_pmap_mem {α : Type*} {β : Type*} {γ : Type*}
    (L : List α) (P_pred : α → Prop)
    (f : ∀ x, P_pred x → β) (g : β → γ) (φ : α → γ)
    (hL : ∀ x ∈ L, P_pred x)
    (hf : ∀ x (hx : x ∈ L), g (f x (hL x hx)) = φ x) :
    (L.pmap f hL).map g = L.map φ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pmap, List.map_cons, List.map_cons,
      hf a (by simp),
      ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
         (fun x hx => hf x (List.mem_cons_of_mem a hx))]

/-- Rational-integer product of Step 1 cycle blocks at leaf `y` and symbol `s`. -/
def GridAllocBase.step1Prod (y : Parts X Z) (s : Fin (Fintype.card J_sym + 1)) : ℤ :=
  ∏ g' : Gal(E/ℚ), ∏ j : Fin (Fintype.card J_sym),
    if s.val ≤ j.val then ∏ i : Fin ((B.a_yg y g').n j), (B.cycData y g' j i).2.2 else 1

theorem GridAllocBase.step1Prod_natAbs_pos (y : Parts X Z) (s : Fin (Fintype.card J_sym + 1)) :
    1 ≤ (B.step1Prod y s).natAbs := by
  refine Int.natAbs_pos.mpr ?_
  unfold GridAllocBase.step1Prod
  refine Finset.prod_ne_zero_iff.mpr fun g' _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs
  · refine Finset.prod_ne_zero_iff.mpr fun i _ h0 => ?_
    have hna := (B.cycData_spec y g' j i).1
    rw [h0, Int.natAbs_zero] at hna
    exact ((B.a_yg y g').p j i).property.ne_zero hna.symm
  · exact one_ne_zero

theorem GridAllocBase.log_abs_step1Prod (y : Parts X Z) (s : Fin (Fintype.card J_sym + 1)) :
    Real.log |(B.step1Prod y s : ℝ)| =
      ∑ g' : Gal(E/ℚ), ∑ j : Fin (Fintype.card J_sym),
        if s.val ≤ j.val then
          ∑ i : Fin ((B.a_yg y g').n j), Real.log (((B.a_yg y g').p j i).val : ℝ)
        else 0 := by
  unfold GridAllocBase.step1Prod
  push_cast
  rw [abs_prod, Real.log_prod fun g' _ => by
    rw [abs_ne_zero]
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun j _ => by
      split_ifs
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => by
          intro h0
          have hna := (B.cycData_spec y g' j i).1
          rw [h0, Int.natAbs_zero] at hna
          exact ((B.a_yg y g').p j i).property.ne_zero hna.symm
      · exact one_ne_zero)]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [abs_prod, Real.log_prod fun j _ => by
    rw [abs_ne_zero]
    split_ifs
    · exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ h0 => by
        have hna := (B.cycData_spec y g' j i).1
        rw [h0, Int.natAbs_zero] at hna
        exact ((B.a_yg y g').p j i).property.ne_zero hna.symm
    · exact one_ne_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [abs_prod, Real.log_prod fun i _ => by
      rw [abs_ne_zero]
      exact_mod_cast show (B.cycData y g' j i).2.2 ≠ 0 from fun h0 => by
        have hna := (B.cycData_spec y g' j i).1
        rw [h0, Int.natAbs_zero] at hna
        exact ((B.a_yg y g').p j i).property.ne_zero hna.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hna := (B.cycData_spec y g' j i).1
    have hab : |((B.cycData y g' j i).2.2 : ℝ)| = (((B.a_yg y g').p j i).val : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, hna]
      norm_cast
    rw [hab]
  · simp

theorem GridPassEnv.step1Passes_playFactor_eq (r : Fin G)
    (s : Fin (Fintype.card J_sym + 1)) (y : Parts X Z) (i_k : Fin n_kit) :
    playFactor (P.step1Passes r s) (y, i_k) = (B.step1Prod y s : 𝓞 E) := by
  rw [playFactor_eq_prod_map]
  unfold GridPassEnv.step1Passes
  let F := ((List.finRange (fillerCount A B.a_yg)).reverse.filter
    (fun idx => decide (s < fillerGrp A B.a_yg idx)))
  have hfin_nd : (List.finRange (fillerCount A B.a_yg)).Nodup := List.nodup_finRange _
  have hrev_nd : (List.finRange (fillerCount A B.a_yg)).reverse.Nodup :=
    List.nodup_reverse.mpr hfin_nd
  have hfilt_nd : F.Nodup := hrev_nd.filter _
  have hto : F.toFinset = Finset.univ.filter (fun idx => s < fillerGrp A B.a_yg idx) := by
    ext idx
    simp [F]
  have hmem : ∀ idx (h : idx ∈ F), s < fillerGrp A B.a_yg idx := fun idx h =>
    of_decide_eq_true (List.mem_filter.mp (show idx ∈
      (List.finRange (fillerCount A B.a_yg)).reverse.filter
        (fun idx => decide (s < fillerGrp A B.a_yg idx)) from h)).2
  have hmap :
      (F.pmap (fun idx h => P.step1PassAt r idx (lt_of_le_of_lt (Fin.zero_le s) (hmem idx h)))
          (fun _ hx => hx)).map (fun u => (u.s (y, i_k)).factor) =
      F.map (fun idx => if hlt : s < fillerGrp A B.a_yg idx then
        ((P.step1PassAt r idx (lt_of_le_of_lt (Fin.zero_le s) hlt)).s (y, i_k)).factor else 1) :=
    list_map_pmap_mem F (fun idx => idx ∈ F)
      (fun idx h => P.step1PassAt r idx (lt_of_le_of_lt (Fin.zero_le s) (hmem idx h)))
      (fun u => (u.s (y, i_k)).factor) _
      (fun _ hx => hx) fun idx hx => by
        have hlt : s < fillerGrp A B.a_yg idx := hmem idx hx
        simp only [hlt, ↓reduceDIte]
  change ((F.pmap (fun idx h => P.step1PassAt r idx (lt_of_le_of_lt (Fin.zero_le s) (hmem idx h)))
      (fun _ hx => hx)).map
    (fun u => (u.s (y, i_k)).factor)).prod = _
  rw [hmap, list_map_prod_eq_finset F hfilt_nd _, hto]
  have hf_eq :
      (∏ idx ∈ Finset.univ.filter (fun idx => s < fillerGrp A B.a_yg idx),
        if hlt : s < fillerGrp A B.a_yg idx then
          ((P.step1PassAt r idx (lt_of_le_of_lt (Fin.zero_le s) hlt)).s (y, i_k)).factor
        else 1) =
      ∏ p : FillerSigma A B.a_yg,
        if hlt : s < p.1 then
          ((P.step1PassAt r (eFiller A B.a_yg p)
            (by
              rw [fillerGrp, Equiv.symm_apply_apply]
              exact lt_of_le_of_lt (Fin.zero_le s) hlt)).s (y, i_k)).factor
        else 1 := by
    rw [Finset.prod_filter]
    have hcon :
        (∏ idx : Fin (fillerCount A B.a_yg),
          if s < fillerGrp A B.a_yg idx then
            if hlt : s < fillerGrp A B.a_yg idx then
              ((P.step1PassAt r idx (lt_of_le_of_lt (Fin.zero_le s) hlt)).s (y, i_k)).factor
            else 1
          else 1) =
        ∏ idx : Fin (fillerCount A B.a_yg),
          if hlt : s < fillerGrp A B.a_yg idx then
            ((P.step1PassAt r idx (lt_of_le_of_lt (Fin.zero_le s) hlt)).s (y, i_k)).factor
          else 1 := by
      refine Finset.prod_congr rfl fun idx _ => ?_
      by_cases hlt : s < fillerGrp A B.a_yg idx <;> simp [hlt]
    rw [hcon]
    refine (Fintype.prod_equiv (eFiller A B.a_yg) _ _ fun p => ?_).symm
    have hg_eq : fillerGrp A B.a_yg (eFiller A B.a_yg p) = p.1 := by simp [fillerGrp]
    by_cases hlt : s < p.1
    · have hlt' : s < fillerGrp A B.a_yg (eFiller A B.a_yg p) := by rw [hg_eq]; exact hlt
      simp only [hlt, hlt', ↓reduceDIte]
    · have hlt' : ¬ s < fillerGrp A B.a_yg (eFiller A B.a_yg p) := by rw [hg_eq]; exact hlt
      simp only [hlt, hlt', ↓reduceDIte]
  rw [hf_eq, Fintype.prod_sigma, Fin.prod_univ_succ]
  have h0 :
      (∏ a : Σ y' : Parts X Z, Σ g' : Gal(E/ℚ), GroupPiece A B.a_yg 0 y' g',
        if hlt : s < (0 : Fin (Fintype.card J_sym + 1)) then
          ((P.step1PassAt r (eFiller A B.a_yg ⟨0, a⟩)
            (by
              rw [fillerGrp, Equiv.symm_apply_apply]
              exact lt_of_le_of_lt (Fin.zero_le s) hlt)).s (y, i_k)).factor else 1) = 1 := by
    refine Finset.prod_eq_one fun a _ => ?_
    have hnot : ¬ s < 0 := Fin.not_lt_zero s
    simp only [hnot, ↓reduceDIte]
  rw [h0, one_mul]
  have hsucc : ∀ j : Fin (Fintype.card J_sym),
      (∏ a : Σ y' : Parts X Z, Σ g' : Gal(E/ℚ), GroupPiece A B.a_yg j.succ y' g',
        if hlt : s < j.succ then
          ((P.step1PassAt r (eFiller A B.a_yg ⟨j.succ, a⟩)
            (by
              rw [fillerGrp, Equiv.symm_apply_apply]
              exact lt_of_le_of_lt (Fin.zero_le s) hlt)).s (y, i_k)).factor else 1) =
      ∏ g' : Gal(E/ℚ),
        if s.val ≤ j.val then ∏ i : Fin ((B.a_yg y g').n j), ((B.cycData y g' j i).2.2 : 𝓞 E) else 1 := by
    intro j
    have hle : s.val ≤ j.val ↔ s < j.succ :=
      (Nat.lt_succ_iff (m := s.val) (n := j.val)).symm
    by_cases hlt : s < j.succ
    · have hsj : s.val ≤ j.val := hle.mpr hlt
      simp only [hlt, hsj, ↓reduceDIte, ↓reduceIte]
      rw [Fintype.prod_sigma]
      have hother : ∀ y' : Parts X Z, y' ≠ y →
          (∏ a : Σ g' : Gal(E/ℚ), GroupPiece A B.a_yg j.succ y' g',
            ((P.step1PassAt r (eFiller A B.a_yg ⟨j.succ, y', a⟩)
              (by
                rw [fillerGrp, Equiv.symm_apply_apply]
                exact lt_of_le_of_lt (Fin.zero_le s) hlt)).s (y, i_k)).factor) = 1 := by
        intro y' hy'
        rw [Fintype.prod_sigma]
        refine Finset.prod_eq_one fun g' _ => Finset.prod_eq_one fun p _ => ?_
        have heq : (eFiller A B.a_yg).symm (eFiller A B.a_yg ⟨j.succ, y', g', p⟩) =
            ⟨j.succ, y', g', p⟩ := Equiv.symm_apply_apply _ _
        let p' : Fin ((B.a_yg y' g').n j) × Fin (Module.finrank ℚ E) := p
        have heq' : (eFiller A B.a_yg).symm (eFiller A B.a_yg ⟨j.succ, y', g', p⟩) =
            ⟨j.succ, y', g', (p'.1, p'.2)⟩ := heq
        rw [P.step1PassAt_s_factor r _ _ heq' y i_k]
        simp only [hy'.symm, ↓reduceIte]
      rw [Finset.prod_eq_single y (fun y' _ hy' => hother y' hy')
        (fun hy => absurd (Finset.mem_univ y) hy)]
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun g' _ => ?_
      change (∏ p : Fin ((B.a_yg y g').n j) × Fin (Module.finrank ℚ E),
          ((P.step1PassAt r (eFiller A B.a_yg ⟨j.succ, y, g', p⟩)
            (by
              rw [fillerGrp, Equiv.symm_apply_apply]
              exact lt_of_le_of_lt (Fin.zero_le s) hlt)).s (y, i_k)).factor) = _
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcon : (∏ d : Fin (Module.finrank ℚ E),
          ((P.step1PassAt r (eFiller A B.a_yg ⟨j.succ, y, g', (i, d)⟩)
            (by
              rw [fillerGrp, Equiv.symm_apply_apply]
              exact lt_of_le_of_lt (Fin.zero_le s) hlt)).s (y, i_k)).factor) =
          ∏ d : Fin (Module.finrank ℚ E), ((B.cycData y g' j i).2.1 (galEquiv E d)).factor := by
        refine Finset.prod_congr rfl fun d _ => ?_
        have heq : (eFiller A B.a_yg).symm (eFiller A B.a_yg ⟨j.succ, y, g', (i, d)⟩) =
            ⟨j.succ, y, g', (i, d)⟩ := Equiv.symm_apply_apply _ _
        rw [P.step1PassAt_s_factor r _ _ heq y i_k]
        simp only [↓reduceIte]
      rw [hcon, Fintype.prod_equiv (galEquiv E) _
        (fun δ => ((B.cycData y g' j i).2.1 δ).factor) (fun _ => rfl)]
      exact (B.cycData_spec y g' j i).2.1
    · have hnot : ¬ s.val ≤ j.val := mt hle.mp hlt
      simp only [hlt, hnot, ↓reduceDIte, ↓reduceIte]
      simp
  simp_rw [hsucc]
  rw [Finset.prod_comm]
  unfold GridAllocBase.step1Prod
  push_cast
  rfl

/-- Combined rational-integer `playFactor` multiplier of `P.jointPasses r z v` at leaf `y`. -/
def GridAllocBase.jointFactor (y : Parts X Z) (s : Fin (Fintype.card J_sym + 1)) : ℤ :=
  B.step1Prod y s * ((B.p (some s)).val : ℤ)

theorem GridAllocBase.jointFactor_natAbs_pos (y : Parts X Z) (s : Fin (Fintype.card J_sym + 1)) :
    1 ≤ (B.jointFactor y s).natAbs := by
  unfold GridAllocBase.jointFactor
  rw [Int.natAbs_mul]
  exact Nat.mul_pos (B.step1Prod_natAbs_pos y s)
    (by
      have hp : ((B.p (some s)).val : ℤ).natAbs = (B.p (some s)).val := Int.natAbs_natCast _
      rw [hp]
      exact ((B.p (some s)).property.pos))

theorem GridPassEnv.jointPasses_playFactor_eq [Nonempty (Parts X Z)]
    (r : Fin G) (z : Fin m₁) (v : Fin (r₄Card J_sym n_coord))
    (y : Parts X Z) (i_k : Fin n_kit) :
    playFactor (P.jointPasses r z v) (y, i_k) =
      (B.jointFactor y (symOf B.e_rk v) : 𝓞 E) := by
  unfold GridPassEnv.jointPasses
  by_cases hv0 : symOf B.e_rk v = 0
  · simp only [hv0, ↓reduceIte]
    rw [playFactor_eq_prod_map, List.map_append, List.prod_append,
      ← playFactor_eq_prod_map (P.step1Passes r 0) (y, i_k),
      P.step1Passes_playFactor_eq r 0 y i_k]
    simp only [List.map_singleton, List.prod_singleton, P.step2Pass_s_factor]
    unfold GridAllocBase.jointFactor
    push_cast
    rfl
  · simp only [hv0, ↓reduceIte]
    rw [playFactor_eq_prod_map, List.map_append, List.prod_append,
      ← playFactor_eq_prod_map (P.step1Passes r (symOf B.e_rk v)) (y, i_k),
      P.step1Passes_playFactor_eq r (symOf B.e_rk v) y i_k]
    simp only [List.map_singleton, List.prod_singleton, P.step2Pass_s_factor]
    unfold GridAllocBase.jointFactor
    push_cast
    rfl

theorem GridAllocBase.log_abs_jointFactor (y : Parts X Z) (s : Fin (Fintype.card J_sym + 1)) :
    Real.log |(B.jointFactor y s : ℝ)| =
      Real.log |(B.step1Prod y s : ℝ)| + ordinary B.p s := by
  have h1 : |(B.step1Prod y s : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (by
      exact_mod_cast Int.natAbs_ne_zero.mp (Nat.pos_iff_ne_zero.mp (B.step1Prod_natAbs_pos y s)))
  have h2 : |((B.p (some s)).val : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (by exact_mod_cast (B.p (some s)).property.ne_zero)
  have h3 : |((B.p (some s)).val : ℝ)| = ((B.p (some s)).val : ℝ) :=
    abs_of_pos (by exact_mod_cast (B.p (some s)).property.pos)
  unfold GridAllocBase.jointFactor ordinary
  push_cast
  rw [abs_mul, Real.log_mul h1 h2, h3]

private theorem sum_ite_increment_telescope {N : ℕ} (f : Fin (N + 1) → ℝ) (s : Fin (N + 1)) :
    (∑ j : Fin N, if s.val ≤ j.val then f j.succ - f j.castSucc else 0) =
      f (Fin.last N) - f s := by
  induction N with
  | zero =>
    have hs0 : s = 0 := Fin.ext (by omega)
    subst hs0
    simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hsl : s.val = N + 1
    · have hs : s = Fin.last (N + 1) := Fin.ext (by simpa using hsl)
      subst hs
      have h1 : ∀ j : Fin N, ¬ (Fin.last (N + 1)).val ≤ j.castSucc.val := fun j => by
        simp only [Fin.val_last, Fin.val_castSucc]; omega
      have h2 : ¬ (Fin.last (N + 1)).val ≤ (Fin.last N).val := by
        simp only [Fin.val_last]; omega
      have hsum0 : (∑ j : Fin N, if (Fin.last (N + 1)).val ≤ j.castSucc.val then
          f j.castSucc.succ - f j.castSucc.castSucc else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp only [h1 j, ↓reduceIte]
      rw [hsum0]
      simp only [h2, ↓reduceIte]
      ring
    · have hs_lt : s.val < N + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp s.isLt) hsl
      let s' : Fin (N + 1) := ⟨s.val, hs_lt⟩
      have hs_eq : s = s'.castSucc := Fin.ext rfl
      have hs_last : s.val ≤ (Fin.last N).val := by
        change s.val ≤ N
        exact Nat.le_of_lt_succ hs_lt
      have ih' := ih (fun t => f t.castSucc) s'
      have hsum_eq : (∑ j : Fin N, if s.val ≤ j.castSucc.val then
          f j.castSucc.succ - f j.castSucc.castSucc else 0) =
          ∑ j : Fin N, if s'.val ≤ j.val then
            f j.succ.castSucc - f j.castSucc.castSucc else 0 :=
        Finset.sum_congr rfl fun j _ => rfl
      rw [hsum_eq, ih']
      simp only [hs_last, ↓reduceIte]
      have hfl : (Fin.last N).succ = Fin.last (N + 1) := Fin.ext rfl
      rw [hfl]
      have hs'_eq : f s'.castSucc = f s := congrArg f hs_eq.symm
      rw [hs'_eq]
      ring

private theorem sum_log_p_le_w (y : Parts X Z) (g' : Gal(E/ℚ))
    (j : Fin (Fintype.card J_sym)) :
    (∑ i : Fin ((B.a_yg y g').n j), Real.log (((B.a_yg y g').p j i).val : ℝ)) ≤
      ∑ i : Fin ((B.a_yg y g').n j), (B.a_yg y g').w j i :=
  Finset.sum_le_sum fun i _ => ((B.a_yg y g').valid j i).2.2.2.1

private theorem allocation_sum_w_eq {K : Type} [Field K] [NumberField K]
    {k G_a D_a e_a : ℕ} {C_a : ℝ} {p₀_a : Nat.Primes} {R_a B_a : Fin (k + 1) → ℝ}
    (a : Allocation K C_a D_a G_a e_a p₀_a R_a B_a) (he : 0 < e_a) (hB0 : B_a 0 = 0)
    (j : Fin k) :
    (e_a : ℝ) * (∑ i : Fin (a.n j), a.w j i) = increment R_a B_a j := by
  have hrun : ∀ s : Fin (k + 1),
      (∑ x : RunIndex a.n e_a s, a.width s x) =
        ∑ q : Fin s.val, (e_a : ℝ) * ∑ i : Fin (a.n (earlier s q)), a.w (earlier s q) i := by
    intro s
    unfold RunIndex Allocation.width
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (Finset.mul_sum univ (fun i => a.w (PrimeSplit.earlier s q) i) (e_a : ℝ)).symm
  have hsucc := a.fit j.succ he hB0
  have hcast := a.fit j.castSucc he hB0
  rw [hrun j.succ] at hsucc
  rw [hrun j.castSucc] at hcast
  have hsplit :
      (∑ q : Fin j.succ.val, (e_a : ℝ) * ∑ i : Fin (a.n (PrimeSplit.earlier j.succ q)),
          a.w (PrimeSplit.earlier j.succ q) i) =
        (∑ q : Fin j.castSucc.val, (e_a : ℝ) * ∑ i : Fin (a.n (PrimeSplit.earlier j.castSucc q)),
          a.w (PrimeSplit.earlier j.castSucc q) i) +
        (e_a : ℝ) * ∑ i : Fin (a.n j), a.w j i := by
    change (∑ q : Fin (j.val + 1), _) = (∑ q : Fin j.val, _) + _
    rw [Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_) ?_
    · have heq : PrimeSplit.earlier j.succ q.castSucc = PrimeSplit.earlier j.castSucc q := Fin.ext rfl
      rw [heq]
    · have heq : PrimeSplit.earlier j.succ (Fin.last j.val) = j := Fin.ext (by simp [PrimeSplit.earlier])
      rw [heq]
  unfold PrimeSplit.increment
  linarith only [hsucc, hcast, hsplit]

theorem GridPassEnv.sum_log_jointFactor_le_credit
    (D₀ : ℝ) (r_menu : (E →+* ℂ) → ℝ) (hr_menu : ∀ τ, 0 < r_menu τ)
    [Profiles] [DecidableEq J_sym]
    (a : History G (Fin m₁)) (r : Fin G) (z : Fin m₁) (v : Fin (r₄Card J_sym n_coord)) :
    (Module.finrank ℚ E : ℝ) *
        ∑ y : Parts X Z, Real.log |(B.jointFactor y (symOf B.e_rk v) : ℝ)| ≤
      (markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
          (GridPassEnv.tauFill (B := B))
          P.bandFill_bound P.bandFill_sep r_menu hr_menu).credit
        (Function.update a r (some z)) r v := by
  let s := symOf B.e_rk v
  have hd_pos : (0 : ℝ) < Module.finrank ℚ E :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := E))
  have hcard_gal : (Fintype.card (Gal(E/ℚ)) : ℝ) = Module.finrank ℚ E := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hleaf : ∀ y : Parts X Z,
      (Module.finrank ℚ E : ℝ) * Real.log |(B.jointFactor y s : ℝ)| ≤
        ∑ g' : Gal(E/ℚ),
          ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) + symVol A y g' s) := by
    intro y
    rw [B.log_abs_jointFactor y s, B.log_abs_step1Prod y s, mul_add, Finset.mul_sum]
    have hstep1 :
        (∑ g' : Gal(E/ℚ), (Module.finrank ℚ E : ℝ) * ∑ j : Fin (Fintype.card J_sym),
          if s.val ≤ j.val then ∑ i : Fin ((B.a_yg y g').n j),
            Real.log (((B.a_yg y g').p j i).val : ℝ) else 0) ≤
        ∑ g' : Gal(E/ℚ), ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) -
          (ordinary B.p s - symVol A y g' s)) := by
      refine Finset.sum_le_sum fun g' _ => ?_
      rw [Finset.mul_sum]
      calc (∑ j : Fin (Fintype.card J_sym), (Module.finrank ℚ E : ℝ) *
            if s.val ≤ j.val then ∑ i : Fin ((B.a_yg y g').n j),
              Real.log (((B.a_yg y g').p j i).val : ℝ) else 0)
          = ∑ j : Fin (Fintype.card J_sym), if s.val ≤ j.val then
              (Module.finrank ℚ E : ℝ) * ∑ i : Fin ((B.a_yg y g').n j),
                Real.log (((B.a_yg y g').p j i).val : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        _ ≤ ∑ j : Fin (Fintype.card J_sym), if s.val ≤ j.val then
              (Module.finrank ℚ E : ℝ) * ∑ i : Fin ((B.a_yg y g').n j), (B.a_yg y g').w j i else 0 := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · exact mul_le_mul_of_nonneg_left (sum_log_p_le_w y g' j) hd_pos.le
            · exact le_rfl
        _ = ∑ j : Fin (Fintype.card J_sym), if s.val ≤ j.val then
              PrimeSplit.increment (ordinary B.p) (symVol A y g') j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · exact allocation_sum_w_eq (B.a_yg y g') Module.finrank_pos (symVol_zero A y g') j
            · rfl
        _ = (ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) -
              (ordinary B.p s - symVol A y g' s) := by
            simpa only [PrimeSplit.increment] using
              sum_ite_increment_telescope (fun t => ordinary B.p t - symVol A y g' t) s
    have hstep2 : (Module.finrank ℚ E : ℝ) * ordinary B.p s =
        ∑ _g' : Gal(E/ℚ), ordinary B.p s := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_gal]
    calc (∑ g' : Gal(E/ℚ), (Module.finrank ℚ E : ℝ) * ∑ j : Fin (Fintype.card J_sym),
            if s.val ≤ j.val then ∑ i : Fin ((B.a_yg y g').n j),
              Real.log (((B.a_yg y g').p j i).val : ℝ) else 0) +
          (Module.finrank ℚ E : ℝ) * ordinary B.p s
        ≤ (∑ g' : Gal(E/ℚ), ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) -
              (ordinary B.p s - symVol A y g' s))) + ∑ _g' : Gal(E/ℚ), ordinary B.p s := by
          linarith only [hstep1, hstep2]
      _ = ∑ g' : Gal(E/ℚ),
            ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) + symVol A y g' s) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g' _ => by ring
  have hsum : (Module.finrank ℚ E : ℝ) *
      ∑ y : Parts X Z, Real.log |(B.jointFactor y s : ℝ)| ≤
      (∑ y : Parts X Z, ∑ g' : Gal(E/ℚ),
        (ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _))) +
      (∑ y : Parts X Z, ∑ g' : Gal(E/ℚ), symVol A y g' s) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun y _ => hleaf y).trans_eq ?_
    simp_rw [Finset.sum_add_distrib]
  have hfill : (∑ y : Parts X Z, ∑ g' : Gal(E/ℚ),
      (ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _))) =
      fillerLen P.bandFill r := by
    unfold fillerLen
    have hlen : ∀ idx : Fin (fillerCount A B.a_yg),
        (P.bandFill (r, idx)).len = fillerWidth A B.a_yg B.hr_ord B.hT idx :=
      fun idx => P.hY_len r idx
    simp_rw [hlen]
    exact (sum_fillerWidth_eq A B.a_yg B.hr_ord B.hT).symm
  have hmark : (∑ y : Parts X Z, ∑ g' : Gal(E/ℚ), symVol A y g' s) =
      (marked A B.e_rk D₀ P.J₀ r_menu hr_menu).credit (Function.update a r (some z)) r v := by
    exact (marked_credit_update_eq_sum_symVol A B.e_rk D₀ P.J₀ r_menu hr_menu a r z v).symm
  rw [markedFill_credit_update A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
    (GridPassEnv.tauFill (B := B)) P.bandFill_bound P.bandFill_sep r_menu hr_menu a r z v]
  linarith only [hsum, hfill, hmark]

theorem GridPassEnv.sum_log_jointFactor_le_credit_of_some
    (D₀ : ℝ) (r_menu : (E →+* ℂ) → ℝ) (hr_menu : ∀ τ, 0 < r_menu τ)
    [Profiles] [DecidableEq J_sym]
    {a : History G (Fin m₁)} {r : Fin G} {z : Fin m₁} (ha : a r = some z)
    (v : Fin (r₄Card J_sym n_coord)) :
    (Module.finrank ℚ E : ℝ) *
        ∑ y : Parts X Z, Real.log |(B.jointFactor y (symOf B.e_rk v) : ℝ)| ≤
      (markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
          (GridPassEnv.tauFill (B := B))
          P.bandFill_bound P.bandFill_sep r_menu hr_menu).credit a r v := by
  have h := P.sum_log_jointFactor_le_credit D₀ r_menu hr_menu a r z v
  rwa [show Function.update a r (some z) = a from Function.update_eq_self_iff.mpr ha.symm] at h

theorem markedFill_credit_none [Profiles] [DecidableEq J_sym]
    (D₀ : ℝ) (r_menu : (E →+* ℂ) → ℝ) (hr_menu : ∀ τ, 0 < r_menu τ)
    {a : History G (Fin m₁)} {r : Fin G} (ha : a r = none)
    (v : Fin (r₄Card J_sym n_coord)) :
    (markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
        (GridPassEnv.tauFill (B := B))
        P.bandFill_bound P.bandFill_sep r_menu hr_menu).credit a r v = 0 := by
  unfold Menu.credit Menu.ledger
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with hpos
  · refine Finset.sum_eq_zero fun x _ => ?_
    have hnone : a ((markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
        (GridPassEnv.tauFill (B := B))
        P.bandFill_bound P.bandFill_sep r_menu hr_menu).R.pos u) = none := by
      rw [hpos, ha]
    simp [hnone]
  · rfl

end PlayFactorAndCredit

/-! ## Section 2: `playErr` Norm Bounds, Emission, and `RawPacketShift` -/

section PlayErrAndRawPacketShift

open Erdos137.Scalar.Frame.Cold.Prior.Output Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Carry

section CoordBlocksHelpers

private def coordBlocksUp {K σ ι₀ P : Type} [Field K] [NumberField K]
    {G n b : ℕ} {t_top : ℝ} {p₀ : PUnit.{1} → P → Fin b → ι₀}
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (a : History G σ) (q : Fin G → Fin n) : ℕ → List (List (Pass K ι₀ p₀ t_top))
  | 0 => []
  | k + 1 =>
    if hk : k < G then
      coordBlocksUp passes a q k ++
        [match a ⟨k, hk⟩ with | none => [] | some s => passes ⟨k, hk⟩ s (q ⟨k, hk⟩)]
    else coordBlocksUp passes a q k

private theorem coordRun_eq_coordBlocksUp_flatten {K σ ι₀ P : Type} [Field K] [NumberField K]
    {G n b : ℕ} {t_top : ℝ} {p₀ : PUnit.{1} → P → Fin b → ι₀}
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (a : History G σ) (q : Fin G → Fin n) (k : ℕ) :
    Joint.run (fun i s ys => ys ++ passes i s (q i)) [] a k =
      (coordBlocksUp passes a q k).flatten := by
  induction k with
  | zero => simp [Joint.run, coordBlocksUp]
  | succ k ih =>
    change (if h : k < G then
      match a ⟨k, h⟩ with
      | none => Joint.run (fun i s ys => ys ++ passes i s (q i)) [] a k
      | some s => Joint.run (fun i s ys => ys ++ passes i s (q i)) [] a k ++ passes ⟨k, h⟩ s (q ⟨k, h⟩)
      else Joint.run (fun i s ys => ys ++ passes i s (q i)) [] a k) =
        (coordBlocksUp passes a q (k + 1)).flatten
    unfold coordBlocksUp
    split_ifs with hk
    · cases h : a ⟨k, hk⟩ with
      | none => simp [ih]
      | some s => simp [ih]
    · exact ih

theorem coordSeq_eq_coordBlocksUp_flatten {K σ ι₀ P : Type} [Field K] [NumberField K]
    {G n b : ℕ} {t_top : ℝ} {p₀ : PUnit.{1} → P → Fin b → ι₀}
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (a : History G σ) (q : Fin G → Fin n) :
    coordSeq passes a q = (coordBlocksUp passes a q G).flatten :=
  coordRun_eq_coordBlocksUp_flatten passes a q G

private theorem coordBlocksUp_length {K σ ι₀ P : Type} [Field K] [NumberField K]
    {G n b : ℕ} {t_top : ℝ} {p₀ : PUnit.{1} → P → Fin b → ι₀}
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (a : History G σ) (q : Fin G → Fin n) (k : ℕ) :
    (coordBlocksUp passes a q k).length ≤ k := by
  induction k with
  | zero => simp [coordBlocksUp]
  | succ k ih =>
    unfold coordBlocksUp
    split_ifs
    · simp only [List.length_append, List.length_singleton]
      exact Nat.add_le_add_right ih 1
    · exact Nat.le_succ_of_le ih

private theorem coordBlocksUp_mem {K σ ι₀ P : Type} [Field K] [NumberField K]
    {G n b : ℕ} {t_top : ℝ} {p₀ : PUnit.{1} → P → Fin b → ι₀}
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (a : History G σ) (q : Fin G → Fin n) (k : ℕ)
    {blk : List (Pass K ι₀ p₀ t_top)} (hmem : blk ∈ coordBlocksUp passes a q k) :
    blk = [] ∨ ∃ (r : Fin G) (z : σ), r.val < k ∧ a r = some z ∧ blk = passes r z (q r) := by
  induction k with
  | zero => simp [coordBlocksUp] at hmem
  | succ k ih =>
    unfold coordBlocksUp at hmem
    split_ifs at hmem with hk
    · rcases List.mem_append.mp hmem with h1 | h2
      · rcases ih h1 with rfl | ⟨r, z, hr, ha, hb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨r, z, Nat.lt_succ_of_lt hr, ha, hb⟩
      · rw [List.mem_singleton] at h2
        cases h : a ⟨k, hk⟩ with
        | none =>
          rw [h] at h2
          exact Or.inl h2
        | some z =>
          rw [h] at h2
          exact Or.inr ⟨⟨k, hk⟩, z, Nat.lt_succ_self k, h, h2⟩
    · rcases ih hmem with rfl | ⟨r, z, hr, ha, hb⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r, z, Nat.lt_succ_of_lt hr, ha, hb⟩

end CoordBlocksHelpers

variable {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
  [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
  {V U : J_sym → Actual E} {fee : J_sym → ℝ}
  {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
  {A : Arrangement hζ V U fee D_leaf} {n_coord G m₁ n_kit : ℕ}
  {C_alloc C₀ : ℝ} {D_alloc : ℕ} {T_supp : Finset (FinPlace E)}
  {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
  (P : GridPassEnv B)

theorem GridPassEnv.jointPasses_length_le [Nonempty (Parts X Z)]
    (r : Fin G) (z : Fin m₁) (v : Fin (r₄Card J_sym n_coord)) :
    (P.jointPasses r z v).length ≤ fillerCount A B.a_yg + 1 := by
  unfold GridPassEnv.jointPasses GridPassEnv.step1Passes
  have hfilt : ∀ s, ((List.finRange (fillerCount A B.a_yg)).reverse.filter
      (fun idx => decide (s < fillerGrp A B.a_yg idx))).length ≤ fillerCount A B.a_yg := fun s => by
    calc ((List.finRange (fillerCount A B.a_yg)).reverse.filter _).length
        ≤ (List.finRange (fillerCount A B.a_yg)).reverse.length := List.length_filter_le _ _
      _ = fillerCount A B.a_yg := by simp
  split_ifs <;> simp only [List.length_append, List.length_singleton, List.length_pmap]
  · exact Nat.add_le_add_right (hfilt 0) 1
  · exact Nat.add_le_add_right (hfilt (symOf B.e_rk v)) 1

theorem GridPassEnv.coordSeq_length_le [Nonempty (Parts X Z)]
    (a : History G (Fin m₁)) (q : Fin G → Fin (r₄Card J_sym n_coord)) :
    (coordSeq P.jointPasses a q).length ≤ G * (fillerCount A B.a_yg + 1) := by
  rw [coordSeq_eq_coordBlocksUp_flatten, List.length_flatten]
  have hle : ∀ l ∈ (coordBlocksUp P.jointPasses a q G).map List.length,
      l ≤ fillerCount A B.a_yg + 1 := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨blk, hmem, rfl⟩
    rcases coordBlocksUp_mem P.jointPasses a q G hmem with rfl | ⟨r, z, _, _, rfl⟩
    · simp
    · exact P.jointPasses_length_le r z (q r)
  calc ((coordBlocksUp P.jointPasses a q G).map List.length).sum
      ≤ ((coordBlocksUp P.jointPasses a q G).map List.length).length * (fillerCount A B.a_yg + 1) := by
        exact List.sum_le_length_nsmul _ _ hle
    _ ≤ G * (fillerCount A B.a_yg + 1) := by
        rw [List.length_map]
        exact Nat.mul_le_mul_right _ (coordBlocksUp_length P.jointPasses a q G)

private theorem GridPassEnv.step1Passes_mem
    {r : Fin G} {s : Fin (Fintype.card J_sym + 1)}
    {a' : Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top}
    (ha' : a' ∈ P.step1Passes r s) :
    ∃ (idx : Fin (fillerCount A B.a_yg)) (hgrp : 0 < fillerGrp A B.a_yg idx),
      a' = P.step1PassAt r idx hgrp := by
  unfold GridPassEnv.step1Passes at ha'
  rcases List.mem_pmap.mp ha' with ⟨idx, hmem, rfl⟩
  exact ⟨idx, lt_of_le_of_lt (Fin.zero_le s)
    (of_decide_eq_true (List.mem_filter.mp hmem).2), rfl⟩

private theorem fillerSigma_succ_of_pos (x : FillerSigma A B.a_yg) (hx : 0 < x.1) :
    ∃ (j_s : Fin (Fintype.card J_sym)) (y' : Parts X Z) (g' : Gal(E/ℚ))
      (i : Fin ((B.a_yg y' g').n j_s)) (d : Fin (Module.finrank ℚ E)),
      x = ⟨j_s.succ, y', g', (i, d)⟩ := by
  rcases x with ⟨j_f, y', g', p⟩
  cases j_f using Fin.cases with
  | zero => exact False.elim ((Fin.not_lt_zero 0 hx))
  | succ j_s =>
    let p' : Fin ((B.a_yg y' g').n j_s) × Fin (Module.finrank ℚ E) := p
    exact ⟨j_s, y', g', p'.1, p'.2, rfl⟩

theorem GridPassEnv.jointPasses_resPrime_log_le [Nonempty (Parts X Z)]
    {R_p : ℝ}
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    {r : Fin G} {z : Fin m₁} {v : Fin (r₄Card J_sym n_coord)}
    {a' : Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top}
    (ha' : a' ∈ P.jointPasses r z v) :
    Real.log (a'.v.resPrime.val : ℝ) ≤ R_p := by
  unfold GridPassEnv.jointPasses at ha'
  have h1 : ∀ {s : Fin (Fintype.card J_sym + 1)},
      a' ∈ P.step1Passes r s → Real.log (a'.v.resPrime.val : ℝ) ≤ R_p := by
    intro s hs
    obtain ⟨idx, hgrp, rfl⟩ := P.step1Passes_mem hs
    have hgrp' : 0 < ((eFiller A B.a_yg).symm idx).1 := hgrp
    obtain ⟨j_s, y', g', i, d, heq⟩ := fillerSigma_succ_of_pos ((eFiller A B.a_yg).symm idx) hgrp'
    rw [P.step1PassAt_resPrime_eq r idx hgrp heq]
    exact hR_a y' g' j_s i
  have h2 : ∀ {z' : Fin m₁} {s : Fin (Fintype.card J_sym + 1)},
      a' = P.step2Pass r z' s → Real.log (a'.v.resPrime.val : ℝ) ≤ R_p := by
    intro z' s heq
    rw [heq, P.step2Pass_v, (B.step2Place_spec s).1]
    exact hR_s s
  split_ifs at ha'
  · rcases List.mem_append.mp ha' with ha1 | ha2
    · exact h1 ha1
    · rw [List.mem_singleton] at ha2
      exact h2 ha2
  · rcases List.mem_append.mp ha' with ha1 | ha2
    · exact h1 ha1
    · rw [List.mem_singleton] at ha2
      exact h2 ha2

theorem GridPassEnv.jointPasses_factor_norm_le [Nonempty (Parts X Z)]
    {R_p : ℝ} (hRp_nn : 0 ≤ R_p)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    {r : Fin G} {z : Fin m₁} {v : Fin (r₄Card J_sym n_coord)}
    {a' : Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top}
    (ha' : a' ∈ P.jointPasses r z v)
    (j_pos : Parts X Z × Fin n_kit) (τ : E →+* ℂ) :
    ‖τ ((a'.s j_pos).factor : E)‖ ≤ Real.exp (R_p + max 0 C_alloc) := by
  unfold GridPassEnv.jointPasses at ha'
  have hM1 : (1 : ℝ) ≤ Real.exp (R_p + max 0 C_alloc) :=
    Real.one_le_exp (add_nonneg hRp_nn (le_max_left 0 C_alloc))
  have h1 : ∀ {s : Fin (Fintype.card J_sym + 1)},
      a' ∈ P.step1Passes r s →
      ‖τ ((a'.s j_pos).factor : E)‖ ≤ Real.exp (R_p + max 0 C_alloc) := by
    intro s hs
    obtain ⟨idx, hgrp, rfl⟩ := P.step1Passes_mem hs
    have hgrp' : 0 < ((eFiller A B.a_yg).symm idx).1 := hgrp
    obtain ⟨j_s, y', g', i, d, heq⟩ := fillerSigma_succ_of_pos ((eFiller A B.a_yg).symm idx) hgrp'
    rw [P.step1PassAt_s_factor_bound r idx hgrp heq j_pos.1 j_pos.2]
    split_ifs
    · refine (B.cycData_norm y' g' j_s i (galEquiv E d) τ).trans (Real.exp_le_exp.mpr ?_)
      have hd1 : (1 : ℝ) ≤ Module.finrank ℚ E :=
        Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := E))
      have hlogp_nn : 0 ≤ Real.log (((B.a_yg y' g').p j_s i).val : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr ((B.a_yg y' g').p j_s i).property.pos)
      calc Real.log (((B.a_yg y' g').p j_s i).val : ℝ) / (Module.finrank ℚ E : ℝ) + C_alloc
          ≤ Real.log (((B.a_yg y' g').p j_s i).val : ℝ) + C_alloc := by
            gcongr
            exact div_le_self hlogp_nn hd1
        _ ≤ R_p + max 0 C_alloc := add_le_add (hR_a y' g' j_s i) (le_max_right 0 C_alloc)
    · simpa using hM1
  have h2 : ∀ {z' : Fin m₁} {s : Fin (Fintype.card J_sym + 1)},
      a' = P.step2Pass r z' s →
      ‖τ ((a'.s j_pos).factor : E)‖ ≤ Real.exp (R_p + max 0 C_alloc) := by
    intro z' s heq
    rw [heq, P.step2Pass_s_factor]
    have hp_pos : (0 : ℝ) < ((B.p (some s)).val : ℝ) :=
      Nat.cast_pos.mpr (B.p (some s)).property.pos
    have hnorm : ‖τ ((((B.p (some s)).val : 𝓞 E) : E))‖ = ((B.p (some s)).val : ℝ) := by
      have hcast : ((((B.p (some s)).val : 𝓞 E) : E)) = ((B.p (some s)).val : E) := by norm_cast
      rw [hcast, map_natCast, Complex.norm_natCast]
    rw [hnorm, ← Real.exp_log hp_pos]
    exact Real.exp_le_exp.mpr ((hR_s s).trans (le_add_of_nonneg_right (le_max_left 0 C_alloc)))
  split_ifs at ha'
  · rcases List.mem_append.mp ha' with ha1 | ha2
    · exact h1 ha1
    · rw [List.mem_singleton] at ha2
      exact h2 ha2
  · rcases List.mem_append.mp ha' with ha1 | ha2
    · exact h1 ha1
    · rw [List.mem_singleton] at ha2
      exact h2 ha2

theorem GridPassEnv.jointPasses_playErr_norm_le [Nonempty (Parts X Z)]
    {R_p : ℝ} (hRp_nn : 0 ≤ R_p)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    {S₀ : Parts X Z × Fin n_kit → Sector}
    (u : Tape E (Parts X Z × Fin n_kit) S₀ B.t_top)
    (r : Fin G) (z : Fin m₁) (v : Fin (r₄Card J_sym n_coord))
    (j_pos : Parts X Z × Fin n_kit)
    (x : (play u (P.jointPasses r z v)).X) (τ : E →+* ℂ) :
    ‖τ (playErr u (P.jointPasses r z v) j_pos x)‖ ≤
      ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
        (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
        (Real.exp R_p * basisSum E τ) := by
  have hM1 : (1 : ℝ) ≤ Real.exp (R_p + max 0 C_alloc) :=
    Real.one_le_exp (add_nonneg hRp_nn (le_max_left 0 C_alloc))
  have hP0 : (0 : ℝ) ≤ Real.exp R_p := (Real.exp_pos R_p).le
  have hpe := playErr_list_norm_le u (P.jointPasses r z v) j_pos x τ hM1 hP0
    (fun a' ha' => P.jointPasses_factor_norm_le hRp_nn hR_s hR_a ha' j_pos τ)
    (fun a' ha' => by
      have hp_pos : (0 : ℝ) < (a'.v.resPrime.val : ℝ) :=
        Nat.cast_pos.mpr a'.v.resPrime.property.pos
      rw [← Real.exp_log hp_pos]
      exact Real.exp_le_exp.mpr (P.jointPasses_resPrime_log_le hR_s hR_a ha'))
  have hlen : (P.jointPasses r z v).length ≤ fillerCount A B.a_yg + 1 :=
    P.jointPasses_length_le r z v
  refine hpe.trans ?_
  exact mul_le_mul
    (mul_le_mul (Nat.cast_le.mpr hlen) (pow_le_pow_right₀ hM1 hlen)
      (pow_nonneg (Real.exp_pos _).le _) (Nat.cast_nonneg _))
    le_rfl (mul_nonneg hP0 (basisSum_nonneg E τ)) (by positivity)

/-- Total rational-integer `playFactor` multiplier across all active steps in history `a`. -/
def GridAllocBase.coordProd (a : History G (Fin m₁))
    (q : Fin G → Fin (r₄Card J_sym n_coord)) (y : Parts X Z) : ℤ :=
  ∏ r : Fin G, match a r with | none => 1 | some _ => B.jointFactor y (symOf B.e_rk (q r))

theorem GridAllocBase.coordProd_natAbs_pos (a : History G (Fin m₁))
    (q : Fin G → Fin (r₄Card J_sym n_coord)) (y : Parts X Z) :
    1 ≤ (B.coordProd a q y).natAbs := by
  refine Int.natAbs_pos.mpr ?_
  unfold GridAllocBase.coordProd
  refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
  cases a r with
  | none => exact one_ne_zero
  | some _ => exact Int.natAbs_ne_zero.mp (Nat.pos_iff_ne_zero.mp (B.jointFactor_natAbs_pos y _))

private theorem coordBlocksUp_playFactor_eq [Nonempty (Parts X Z)]
    (a : History G (Fin m₁)) (q : Fin G → Fin (r₄Card J_sym n_coord))
    (y : Parts X Z) (i_k : Fin n_kit) (k : ℕ) :
    playFactor (coordBlocksUp P.jointPasses a q k).flatten (y, i_k) =
      Int.cast (∏ r : Fin G, (if r.val < k then
        match a r with | none => (1 : ℤ) | some _ => B.jointFactor y (symOf B.e_rk (q r))
      else 1 : ℤ)) := by
  induction k with
  | zero =>
    simp [coordBlocksUp, playFactor]
  | succ k ih =>
    unfold coordBlocksUp
    split_ifs with hk
    · rw [List.flatten_append, List.flatten_singleton, playFactor_append, ih]
      have hsplit :
          (∏ r : Fin G, (if r.val < k + 1 then
              match a r with | none => (1 : ℤ) | some _ => B.jointFactor y (symOf B.e_rk (q r))
            else 1 : ℤ)) =
            (∏ r : Fin G, (if r.val < k then
              match a r with | none => (1 : ℤ) | some _ => B.jointFactor y (symOf B.e_rk (q r))
            else 1 : ℤ)) *
            (match a ⟨k, hk⟩ with | none => (1 : ℤ) | some _ => B.jointFactor y (symOf B.e_rk (q ⟨k, hk⟩))) := by
        have h1 := Finset.prod_erase_mul (univ : Finset (Fin G))
          (fun r : Fin G => (if r.val < k + 1 then
            match a r with | none => (1 : ℤ) | some _ => B.jointFactor y (symOf B.e_rk (q r)) else 1 : ℤ))
          (mem_univ ⟨k, hk⟩)
        have h0 := Finset.prod_erase_mul (univ : Finset (Fin G))
          (fun r : Fin G => (if r.val < k then
            match a r with | none => (1 : ℤ) | some _ => B.jointFactor y (symOf B.e_rk (q r)) else 1 : ℤ))
          (mem_univ ⟨k, hk⟩)
        rw [← h1, ← h0]
        have hk1 : (if (⟨k, hk⟩ : Fin G).val < k + 1 then
            match a ⟨k, hk⟩ with | none => (1 : ℤ) | some _ => B.jointFactor y (symOf B.e_rk (q ⟨k, hk⟩)) else 1 : ℤ) =
            match a ⟨k, hk⟩ with | none => (1 : ℤ) | some _ => B.jointFactor y (symOf B.e_rk (q ⟨k, hk⟩)) := by
          simp
        have hk0 : (if (⟨k, hk⟩ : Fin G).val < k then
            match a ⟨k, hk⟩ with | none => (1 : ℤ) | some _ => B.jointFactor y (symOf B.e_rk (q ⟨k, hk⟩)) else 1 : ℤ) = 1 := by
          simp
        rw [hk1, hk0, mul_one]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun (r : Fin G) hr => ?_) rfl
        have hne : r.val ≠ k := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        have hlt : r.val < k + 1 ↔ r.val < k := by omega
        by_cases hrk : r.val < k
        · simp [hrk, Nat.lt_succ_of_lt hrk]
        · have hnot : ¬ r.val < k + 1 := fun h => hrk (hlt.mp h)
          simp [hrk, hnot]
      cases h : a ⟨k, hk⟩ with
      | none =>
        simp only [playFactor, one_mul]
        rw [hsplit, h, mul_one]
      | some s =>
        rw [P.jointPasses_playFactor_eq ⟨k, hk⟩ s (q ⟨k, hk⟩) y i_k, ← Int.cast_mul,
          mul_comm (B.jointFactor y (symOf B.e_rk (q ⟨k, hk⟩)))]
        exact congrArg (Int.cast (R := 𝓞 E)) (by rw [hsplit, h])
    · rw [ih]
      refine congrArg (Int.cast (R := 𝓞 E)) (Finset.prod_congr rfl fun (r : Fin G) _ => ?_)
      have hlt : r.val < k + 1 ↔ r.val < k := by
        have hr : r.val < G := r.isLt
        omega
      simp [hlt]

theorem GridPassEnv.coordSeq_playFactor_eq [Nonempty (Parts X Z)]
    (a : History G (Fin m₁)) (q : Fin G → Fin (r₄Card J_sym n_coord))
    (y : Parts X Z) (i_k : Fin n_kit) :
    playFactor (coordSeq P.jointPasses a q) (y, i_k) = (B.coordProd a q y : 𝓞 E) := by
  rw [coordSeq_eq_coordBlocksUp_flatten, coordBlocksUp_playFactor_eq]
  refine congrArg (Int.cast (R := 𝓞 E)) ?_
  unfold GridAllocBase.coordProd
  exact Finset.prod_congr rfl fun (r : Fin G) _ => by simp [r.isLt]

theorem GridPassEnv.sum_log_coordProd_le_credit
    (D₀ : ℝ) (r_menu : (E →+* ℂ) → ℝ) (hr_menu : ∀ τ, 0 < r_menu τ)
    [Profiles] [DecidableEq J_sym]
    (a : History G (Fin m₁)) (q : Fin G → Fin (r₄Card J_sym n_coord)) :
    (Module.finrank ℚ E : ℝ) * ∑ y : Parts X Z, Real.log |(B.coordProd a q y : ℝ)| ≤
      ∑ r : Fin G,
        (markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
            (GridPassEnv.tauFill (B := B))
            P.bandFill_bound P.bandFill_sep r_menu hr_menu).credit a r (q r) := by
  have hlog : ∀ y : Parts X Z,
      Real.log |(B.coordProd a q y : ℝ)| =
        ∑ r : Fin G, match a r with
          | none => 0
          | some _ => Real.log |(B.jointFactor y (symOf B.e_rk (q r)) : ℝ)| := by
    intro y
    unfold GridAllocBase.coordProd
    push_cast
    rw [abs_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun r _ => ?_
      cases a r <;> simp
    · intro r _
      rw [abs_ne_zero]
      cases h : a r with
      | none => simp
      | some _ =>
        exact_mod_cast Int.natAbs_ne_zero.mp (Nat.pos_iff_ne_zero.mp (B.jointFactor_natAbs_pos y _))
  simp_rw [hlog]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  cases ha : a r with
  | none =>
    rw [markedFill_credit_none P D₀ r_menu hr_menu ha (q r)]
    simp
  | some z =>
    simpa only using P.sum_log_jointFactor_le_credit_of_some D₀ r_menu hr_menu ha (q r)

theorem GridPassEnv.coordTape_f_norm_le [Nonempty (Parts X Z)]
    {R_p : ℝ} (hRp_nn : 0 ≤ R_p)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    {S₀ : Parts X Z × Fin n_kit → Sector}
    (init₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → Tape E (Parts X Z × Fin n_kit) S₀ B.t_top)
    (a : History G (Fin m₁)) (q : Fin G → Fin (r₄Card J_sym n_coord))
    (y : Parts X Z) (i_k : Fin n_kit) (τ : E →+* ℂ)
    {U₀ : ℝ} (hU₀ : ∀ x₀ : (init₀ q).X, ‖τ ((init₀ q).f (y, i_k) x₀)‖ ≤ U₀)
    (x : (coordTape init₀ P.jointPasses a q).X) :
    ‖τ ((coordTape init₀ P.jointPasses a q).f (y, i_k) x)‖ ≤
      |(B.coordProd a q y : ℝ)| *
        (U₀ + (G : ℝ) * (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
          (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
          (Real.exp R_p * basisSum E τ))) := by
  let E_max : ℝ := ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
    (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
    (Real.exp R_p * basisSum E τ)
  have hE_nn : 0 ≤ E_max :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_pos _).le _))
      (mul_nonneg (Real.exp_pos _).le (basisSum_nonneg E τ))
  have hpf : playFactor (coordBlocksUp P.jointPasses a q G).flatten (y, i_k) =
      (B.coordProd a q y : 𝓞 E) := by
    rw [← coordSeq_eq_coordBlocksUp_flatten]
    exact P.coordSeq_playFactor_eq a q y i_k
  have hnorm_fac :
      ‖τ (playFactor (coordBlocksUp P.jointPasses a q G).flatten (y, i_k) : E)‖ =
        |(B.coordProd a q y : ℝ)| := by
    rw [hpf]
    have hcast : ((B.coordProd a q y : 𝓞 E) : E) = (B.coordProd a q y : E) := by norm_cast
    rw [hcast, map_intCast, Complex.norm_intCast]
  have hsum_le :
      ((coordBlocksUp P.jointPasses a q G).map (fun _ => E_max)).sum ≤ (G : ℝ) * E_max := by
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (coordBlocksUp_length P.jointPasses a q G)) hE_nn
  revert x
  unfold coordTape
  rw [coordSeq_eq_coordBlocksUp_flatten]
  intro x
  have hpb := play_blocks_norm_le (init₀ q) (coordBlocksUp P.jointPasses a q G) (y, i_k) τ
    (fun _ => E_max)
    (fun _ _ => hE_nn)
    (fun blk hmem => by
      rcases coordBlocksUp_mem P.jointPasses a q G hmem with rfl | ⟨r, z, _, _, rfl⟩
      · exact ⟨1, le_rfl, by simp [playFactor]⟩
      · exact ⟨B.jointFactor y (symOf B.e_rk (q r)),
          B.jointFactor_natAbs_pos y _, P.jointPasses_playFactor_eq r z (q r) y i_k⟩)
    (fun blk hmem u x' => by
      rcases coordBlocksUp_mem P.jointPasses a q G hmem with rfl | ⟨r, z, _, _, rfl⟩
      · simp [playErr, hE_nn]
      · exact P.jointPasses_playErr_norm_le hRp_nn hR_s hR_a u r z (q r) (y, i_k) x' τ)
    hU₀ x
  rw [hnorm_fac] at hpb
  exact hpb.trans (mul_le_mul_of_nonneg_left (add_le_add_right hsum_le U₀) (abs_nonneg _))

section InitAndEmission

/-- Linear decomposition of `Shadow.Circuit.width` into base zero-width and leaf sum. -/
theorem circuitWidth_eq_zero_add_sum
    {K P_c S₁ : Type} [Field K] [NumberField K] [Fintype S₁] {n : ℕ} {e : ℝ}
    {weight : P_c → ℝ} {I : P_c → Fin n → Sector}
    (b : Module.Basis S₁ ℤ (𝓞 K)) (Y : P_c → ℝ) (ℓ : ℝ)
    {d : ℕ} {T_s : Finset P_c} {J_c : Sector}
    (C : Shadow.Circuit K P_c n e weight I d T_s J_c) :
    Shadow.Circuit.width b Y ℓ C =
      Shadow.Circuit.width b (fun _ => 0) ℓ C + ∑ l ∈ T_s, Y l := by
  simpa only [zero_add] using circuitWidth_const_add_eq b (fun _ => 0) Y ℓ C

private theorem radius_zero_le
    {K X_s S₁ : Type} [Field K] [Finite X_s] [Fintype S₁] (b : Module.Basis S₁ ℤ (𝓞 K)) {n : ℕ} :
    Shadow.radius b (fun _ : X_s => (0 : Shadow.Vec K n)) ≤ 0 := by
  unfold Shadow.radius Shadow.radii
  have hle : sSup (insert (1 : ℝ) (Set.range fun t : X_s × Fin n × S₁ =>
      |(b.equivFun ((0 : Shadow.Vec K n) t.2.1) t.2.2 : ℝ)|)) ≤ 1 := by
    refine csSup_le (Set.insert_nonempty _ _) ?_
    intro r hr
    rcases hr with rfl | ⟨t, rfl⟩
    · exact le_rfl
    · simp
  exact Real.log_nonpos (le_trans zero_le_one (le_csSup (by
    refine Set.Finite.bddAbove ?_
    exact (Set.finite_range _).insert _) (Set.mem_insert _ _))) hle

private theorem canvasBuild_zero_width_le
    {K P_c S₁ : Type} [Field K] [NumberField K] [Fintype S₁] {n : ℕ} [NeZero n]
    {e : ℝ} {weight : P_c → ℝ} {f_sec : P_c → Sector}
    (b : Module.Basis S₁ ℤ (𝓞 K)) (W ℓ : ℝ) (_hW : 0 ≤ W) (_hℓ : 0 ≤ ℓ)
    {d : ℕ} {T_s : Finset P_c} {J_c : Sector}
    (C : Shadow.Canvas weight e f_sec d T_s J_c) :
    Shadow.Circuit.width b (fun _ => W) ℓ
        (Shadow.Canvas.build (K := K) (n := n) (fun _ _ => 0)
          { m := 0, fst := fun _ i => i.elim0, snd := fun _ i => i.elim0 } C) ≤
      (T_s.card : ℝ) * (W + Shadow.multCost b + Real.log (n + 1 : ℝ)) +
        (Shadow.gateCount (Shadow.Canvas.build (K := K) (n := n) (fun _ _ => 0)
          { m := 0, fst := fun _ i => i.elim0, snd := fun _ i => i.elim0 } C) : ℝ) *
          (Shadow.multCost b + 3 * ℓ) := by
  let B₀ : Shadow.Bil K n := { m := 0, fst := fun _ i => i.elim0, snd := fun _ i => i.elim0 }
  have hinit : Shadow.initial b (fun _ : Fin n => (0 : Shadow.Vec K n)) ≤
      Shadow.multCost b + Real.log (n + 1 : ℝ) := by
    unfold Shadow.initial Shadow.worst Shadow.coeffCost Shadow.expandCost
    have hcoeff : ∀ i : Fin n,
        Shadow.radius b (fun _ : PUnit => (0 : Shadow.Vec K n)) +
          Shadow.multCost b + Real.log (↑(Nat.card (Fin n)) + 1) ≤
          Shadow.multCost b + Real.log (n + 1 : ℝ) := fun _ => by
      have hrz : Shadow.radius b (fun _ : PUnit => (0 : Shadow.Vec K n)) ≤ 0 :=
        radius_zero_le (X_s := PUnit) b
      have hc : (Nat.card (Fin n) : ℝ) = n := by simp
      rw [hc]
      linarith only [hrz]
    have hmc : 0 ≤ Shadow.multCost b + Real.log (n + 1 : ℝ) :=
      add_nonneg (multCost_nonneg' b) (Real.log_nonneg (by linarith))
    exact csSup_le (Set.insert_nonempty _ _) fun r hr => by
      rcases hr with rfl | ⟨w, rfl⟩
      · exact hmc
      · simpa using hcoeff w
  have hinc : Shadow.increment b B₀ ≤ Shadow.multCost b := by
    unfold Shadow.increment Shadow.worst Shadow.expandCost B₀
    have hcard0 : Nat.card (Fin 0) = 0 := Nat.card_fin 0
    rw [hcard0, Set.range_eq_empty]
    simp only [Nat.cast_zero, zero_add, Real.log_one]
    have hsin : sSup (insert (0 : ℝ) (∅ : Set ℝ)) = 0 :=
      le_antisymm (csSup_le (Set.insert_nonempty _ _) (by simp))
        (le_csSup ⟨0, by simp⟩ (Set.mem_insert _ _))
    rw [hsin, add_zero]
  induction C with
  | leaf l hw =>
    simp only [Shadow.Canvas.build, circuitWidth_leaf, gateCount_leaf, card_singleton,
      Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
    linarith only [hinit]
  | @gate d T U a he hd left right ih ik =>
    change Shadow.Circuit.width b (fun _ => W) ℓ
        (Shadow.Circuit.gate a _ hd (Shadow.Canvas.build _ B₀ left) (Shadow.Canvas.build _ B₀ right) B₀) ≤ _
    rw [circuitWidth_gate]
    change _ ≤ _ + (Shadow.gateCount (Shadow.Circuit.gate a _ hd
        (Shadow.Canvas.build _ B₀ left) (Shadow.Canvas.build _ B₀ right) B₀) : ℝ) * (Shadow.multCost b + 3 * ℓ)
    rw [gateCount_gate, card_union_of_disjoint hd]
    push_cast
    linarith only [ih, ik, hinc]

omit [IsGalois ℚ E] in
theorem constFactory_width_le_of_nonneg
    (hz : Z + 1 = 2 ^ n_coord) (η e H_f ℓ_f : ℝ)
    (hN : Shadow.Narrow η (Shadow.maxDepth (Bool × Erdos137.Relative.Cell X) Z n_coord))
    (hηe : η ≤ e) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f)
    (W : ℝ) (hW : 0 ≤ W) [NeZero n_kit] :
    let F := constFactory E X Z n_coord n_kit hz η e H_f ℓ_f hN hηe hH hℓ
    Shadow.Circuit.width F.b (fun _ => W) F.ℓ (F.D PUnit.unit) ≤
      (Fintype.card (Parts X Z) : ℝ) * (W + Shadow.multCost F.b + Real.log (n_kit + 1 : ℝ)) +
        (Fintype.card (Parts X Z) : ℝ) * (Shadow.multCost F.b + 3 * ℓ_f) := by
  intro F
  change Shadow.Circuit.width F.b (fun _ => W) ℓ_f
      (circuitWeaken hηe (Shadow.Canvas.build (fun _ _ => 0)
        { m := 0, fst := fun _ i => i.elim0, snd := fun _ i => i.elim0 }
        (partsCanvas X Z n_coord η hz hN))) ≤ _
  have hbuild := canvasBuild_zero_width_le (n := n_kit) F.b W ℓ_f hW hℓ (partsCanvas X Z n_coord η hz hN)
  have hweaken : ∀ {K P_c S₁ : Type} [Field K] [Fintype S₁] {n : ℕ} {e₁ e₂ : ℝ} (h : e₁ ≤ e₂)
      {weight : P_c → ℝ} {I : P_c → Fin n → Sector} {d : ℕ} {T_s : Finset P_c} {J_c : Sector}
      (b : Module.Basis S₁ ℤ (𝓞 K)) (Y : P_c → ℝ) (ℓ : ℝ)
      (C : Shadow.Circuit K P_c n e₁ weight I d T_s J_c),
      Shadow.Circuit.width b Y ℓ (circuitWeaken h C) = Shadow.Circuit.width b Y ℓ C := by
    intro K P_c S₁ _ _ n e₁ e₂ h weight I d T_s J_c b Y ℓ C
    induction C with
    | leaf => rfl
    | gate _ _ _ _ _ _ ih ik => simp [circuitWeaken, circuitWidth_gate, ih, ik]
  have hgate_weaken : ∀ {K P_c : Type} [Field K] {n : ℕ} {e₁ e₂ : ℝ} (h : e₁ ≤ e₂)
      {weight : P_c → ℝ} {I : P_c → Fin n → Sector} {d : ℕ} {T_s : Finset P_c} {J_c : Sector}
      (C : Shadow.Circuit K P_c n e₁ weight I d T_s J_c),
      Shadow.gateCount (circuitWeaken h C) = Shadow.gateCount C := by
    intro K P_c _ n e₁ e₂ h weight I d T_s J_c C
    induction C with
    | leaf => rfl
    | gate _ _ _ _ _ _ ih ik => simp [circuitWeaken, gateCount_gate, ih, ik]
  rw [hweaken]
  have hg : (Shadow.gateCount (F.D PUnit.unit) : ℝ) ≤ Fintype.card (Parts X Z) := by
    exact_mod_cast constFactory_gateCount_le E X Z n_coord n_kit hz η e H_f ℓ_f hN hηe hH hℓ
  have hmc_nn : 0 ≤ Shadow.multCost F.b + 3 * ℓ_f :=
    add_nonneg (multCost_nonneg' F.b) (by linarith only [hℓ])
  have hcard : (univ : Finset (Parts X Z)).card = Fintype.card (Parts X Z) := Finset.card_univ
  have hcnt : Shadow.gateCount (Shadow.Canvas.build (K := E) (n := n_kit) (fun _ _ => 0)
      { m := 0, fst := fun _ i => i.elim0, snd := fun _ i => i.elim0 }
      (partsCanvas X Z n_coord η hz hN)) = Shadow.gateCount (F.D PUnit.unit) :=
    (hgate_weaken hηe _).symm
  rw [hcard, hcnt] at hbuild
  exact hbuild.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hg hmc_nn))

theorem pad_z_le_one_sub_pow (G d : ℕ)
    (hη_half : etaCirc G ≤ 1 / 2) (hη_eps : 2 * (d : ℝ) * etaCirc G ≤ Calendar.eps G) :
    (Calendar.pad G).z ≤ (1 - etaCirc G) ^ d := by
  have hη_nn : 0 ≤ etaCirc G := (etaCirc_pos G).le
  have hexp1 : Real.exp (-2 * etaCirc G) ≤ 1 - etaCirc G := by
    have hpos : 0 < 1 - etaCirc G := by linarith only [hη_half]
    have h1 : 1 / (1 - etaCirc G) = etaCirc G / (1 - etaCirc G) + 1 := by
      field_simp; ring
    have h2 : etaCirc G / (1 - etaCirc G) + 1 ≤ 2 * etaCirc G + 1 := by
      gcongr
      rw [div_le_iff₀ hpos]
      nlinarith
    have h3 : 1 / (1 - etaCirc G) ≤ Real.exp (2 * etaCirc G) := by
      calc 1 / (1 - etaCirc G) = etaCirc G / (1 - etaCirc G) + 1 := h1
        _ ≤ 2 * etaCirc G + 1 := h2
        _ ≤ Real.exp (2 * etaCirc G) := Real.add_one_le_exp _
    rw [one_div] at h3
    calc Real.exp (-2 * etaCirc G) = Real.exp (-(2 * etaCirc G)) := by congr 1; ring
      _ = (Real.exp (2 * etaCirc G))⁻¹ := Real.exp_neg _
      _ ≤ ((1 - etaCirc G)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hpos) h3
      _ = 1 - etaCirc G := inv_inv _
  calc (Calendar.pad G).z = Real.exp (-Calendar.eps G) := rfl
    _ ≤ Real.exp (-2 * (d : ℝ) * etaCirc G) := Real.exp_le_exp.mpr (by linarith only [hη_eps])
    _ = (Real.exp (-2 * etaCirc G)) ^ d := by
        rw [← Real.exp_nat_mul]
        congr 1; ring
    _ ≤ (1 - etaCirc G) ^ d := by
        gcongr

omit [IsGalois ℚ E] in
theorem portion_depth_le_partsDepthBound {X_m Z₀ d_l : ℕ} (l : Parts X_m Z₀)
    (hw : portion l = 1 / (2 : ℝ) ^ d_l) :
    d_l ≤ partsDepthBound X_m Z₀ := by
  have hpos := portion_pos l
  have hinv : (2 : ℝ) ^ d_l = (portion l)⁻¹ := by
    rw [hw, one_div, inv_inv]
  have hceil : 2 ^ d_l ≤ Nat.ceil ((portion l)⁻¹) := by
    rw [← @Nat.cast_le ℝ]
    push_cast
    rw [hinv]
    exact Nat.le_ceil _
  have hd_le : d_l ≤ Nat.clog 2 (Nat.ceil ((portion l)⁻¹)) := by
    by_contra hlt
    have h1 : Nat.clog 2 (Nat.ceil ((portion l)⁻¹)) < d_l := Nat.lt_of_not_ge hlt
    have hpow : 2 ^ Nat.clog 2 (Nat.ceil ((portion l)⁻¹)) < 2 ^ d_l :=
      Nat.pow_lt_pow_right (by norm_num) h1
    have hclog := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil ((portion l)⁻¹))
    omega
  exact hd_le.trans
    (Finset.le_sup (f := fun j : Parts X_m Z₀ => Nat.clog 2 (Nat.ceil ((portion j)⁻¹)))
      (Finset.mem_univ l))

end InitAndEmission

end PlayErrAndRawPacketShift

section MultiLeafInitDefs

open Erdos137.Scalar.Frame.Cold.Prior.Output Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Carry

/-- Deterministic initial tape at coordinate `q` from a variable-extent `Pool.Kit`. -/
def multiLeafInitTape
    {E : Type} [Field E] [NumberField E]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X_m Z₀ n_kit d_kit G r₄ : ℕ} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X_m) Z₀ n_kit d_kit C_kit ε_kit)
    (f_sec : Parts X_m Z₀ → Sector) (t_top : ℝ)
    (a₀ b₀ : (Fin G → Fin r₄) → ℕ)
    (q : Fin G → Fin r₄) :
    Tape E (Parts X_m Z₀ × Fin n_kit) (fun p => f_sec p.1) t_top where
  X := MultiLeafInput r_kit (a₀ q) (b₀ q)
  finX := inferInstance
  neX := inferInstance
  A := multiLeafEnv r_kit f_sec (a₀ q) (b₀ q)
  f p sym := multiLeafRaw r_kit (a₀ q) (b₀ q) PUnit.unit p.1 sym p.2
  typed p := multiLeafRaw_typed r_kit f_sec (a₀ q) (b₀ q) PUnit.unit p.1 p.2
  U := Empty
  finU := inferInstance
  key := Empty.elim
  act := Empty.elim
  bands := Empty.elim
  top := Empty.elim
  low e := e.elim

theorem multiLeafInitTape_empty
    {E : Type} [Field E] [NumberField E]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X_m Z₀ n_kit d_kit G r₄ : ℕ} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X_m) Z₀ n_kit d_kit C_kit ε_kit)
    (f_sec : Parts X_m Z₀ → Sector) (t_top : ℝ)
    (a₀ b₀ : (Fin G → Fin r₄) → ℕ)
    (q : Fin G → Fin r₄) :
    IsEmpty (multiLeafInitTape r_kit f_sec t_top a₀ b₀ q).U :=
  ⟨Empty.elim⟩

theorem multiLeafInitTape_norm_le
    {E : Type} [Field E] [NumberField E]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X_m Z₀ n_kit d_kit G r₄ : ℕ} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X_m) Z₀ n_kit d_kit C_kit ε_kit)
    (f_sec : Parts X_m Z₀ → Sector) (t_top : ℝ)
    (a₀ b₀ : (Fin G → Fin r₄) → ℕ)
    (q : Fin G → Fin r₄)
    (y : Parts X_m Z₀) (i_k : Fin n_kit)
    (sym : (multiLeafInitTape r_kit f_sec t_top a₀ b₀ q).X) (τ : E →+* ℂ) :
    ‖τ ((multiLeafInitTape r_kit f_sec t_top a₀ b₀ q).f (y, i_k) sym)‖ ≤
      C_kit * Real.exp (portion y *
        Pool.amount v_kit T_kit n_kit
          (Pool.denom (Bool × Erdos137.Relative.Cell X_m) Z₀ * d_kit)
          (Pool.denom (Bool × Erdos137.Relative.Cell X_m) Z₀ * a₀ q)
          (Pool.denom (Bool × Erdos137.Relative.Cell X_m) Z₀ * b₀ q)) :=
  multiLeaf_var_leaf_arch r_kit a₀ b₀ q y sym i_k τ

end MultiLeafInitDefs

/-! ## Section 2b: `asks`/`symOf`, `detTapeFleet` Emission, and `RawPacketShift` -/

section RawPacketShiftSection

open Erdos137.Scalar.Frame.Cold.Prior.Output Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Carry

section GenericEmissionAndTaps

theorem asks_eq_countAt {E J_sym : Type} [Field E] [NumberField E]
    [Fintype J_sym] [DecidableEq J_sym] [IsGalois ℚ E]
    {X Z M n_coord : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    (A : Arrangement hζ V U fee D_leaf)
    (e_rk : Fin (rkCard J_sym n_coord) ≃
      (GraphIndex J_sym (Coordinates n_coord J_sym) ⊕ Coordinates n_coord J_sym))
    {v : Fin (r₄Card J_sym n_coord)} {j : Fin (Fintype.card J_sym)}
    (hv : symOf e_rk v = j.succ) (g : Gal(E/ℚ)) (x_band : ↥A.m.s) :
    asks A e_rk (g, x_band) v =
      countAt (fun y : Parts X Z => x_band ∈ symActive A y g j.succ) Finset.univ := by
  rw [asks_eq_of_symOf_succ A e_rk hv (g, x_band)]
  unfold Arrangement.orders countAt
  congr 1
  ext y
  simp [symActive_succ]

set_option maxHeartbeats 1600000 in
theorem detTapeFleet_emission
    {K ι₀ P Z : Type} [Field K] [NumberField K] [Fintype ι₀] [Fintype Z]
    {S₀ : ι₀ → Sector} {t_top e H₀ : ℝ} {b d : ℕ}
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι₀ S₀ t_top)
    (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} [L.WindowLaws]
    {W : World L.series} {z : W.Val (fun _ => (detTapeFleet u F hs₀).work.Y)}
    (hz : W.Sees ((u.marks.pull (detTapeFleet u F hs₀).work.loc +
        (detTapeFleet u F hs₀).work.aux).read L) z)
    (i : Fin b) (g : Gal(K/ℚ)) (R : P → Prop) (pad : Padding)
    (B_band : Band) {κ₀ : ℝ} (hk : 0 < κ₀) (he : e < 1) (hw : ∀ l, 0 < weight l)
    (ha : ∀ l, R l → ∀ r, u.includes (p₀ PUnit.unit l r) g
      (B_band.scale (weight l * κ₀) (mul_pos (hw l) hk)) pad)
    {h : ℝ} (hH : h ≤ H₀)
    (hh : ∀ l d', weight l = 1 / (2 : ℝ) ^ d' → pad.z ≤ (1 - e) ^ d' ∧ levelTop h d' ≤ t_top)
    {D : Band} (hc : tight e d (B_band.scale κ₀ hk) D) :
    Cold.Emits L W g⁻¹ J D (countAt R T) (levelTop h d)
      (fun a w => (detTapeFleet u F hs₀).out PUnit.unit (z a w) i) := by
  let ht := Alphabet.typedBefore S₀ u.f u.typed p₀ hs₀
  let V := detTapeFleet u F hs₀
  let z₀ : W.Val (fun _ => V.work.Y) := z
  have hread : W.Sees ((u.marks.pull V.work.loc + V.work.aux).read L) z₀ := hz
  rw [Test.read_add, World.sees_sup, Test.read_pull,
    World.sees_comap (.of_forall fun _ => V.work.loc)] at hread
  have haux : W.Sees ((V.work.aux.scale 1).read L) z₀ := by
    rw [Test.scale_one]
    exact hread.2
  have hb := V.ok L W z₀ haux PUnit.unit (Finset.mem_univ PUnit.unit) i
  rw [one_mul] at hb
  refine Branch.emission_any g R pad B_band hk he hw ?_ ?_ ?_ hh
    (Erdos137.Scalar.Frame.Cold.Prior.Carry.branch_lower hb hH) hc
  · intro l hl r
    rw [← hs₀ PUnit.unit l r]
    exact u.read_mark hread.1.2 _ _ _ _ (ha l hl r)
  · intro l r
    exact hread.1.2.assigns.typed (.of_forall fun _ => ht PUnit.unit l r)
  · intro l r
    exact hread.1.2.assigns.zero.map (fun _ x => Alphabet.before u.f p₀ PUnit.unit l x r)

theorem tape_read_mark_padded {K ι : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t : ℝ} (u : Tape K ι S t)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} [L.WindowLaws]
    {W : World L.series} {z : W.Val (fun _ => u.X)} (hz : W.Sees (u.marks.read L) z)
    (j : ι) (g : Gal(K/ℚ)) (B : Band) (G : ℕ)
    (hi : u.includesPadded j g (padded G B)) :
    PaddedRead L W (S j) (Calendar.pad G) B g t (fun i w => u.f j (z i w)) := by
  obtain ⟨i, rfl, rfl, hbi, hti⟩ := hi
  rw [Tape.marks, Test.read_sum, World.sees_finset_sup] at hz
  have h := mark_seen _ (hz.2 i (Finset.mem_univ i))
  rw [hti, hbi] at h
  intro D hD
  obtain ⟨k, rfl⟩ := (slice3_all G B D).mpr hD
  have hle := slice3_le G B k
  refine h.mono ((padded G B).window_up 0 t).toRadial ((slice3 G B k).window_up 0 t).toRadial
    fun r _ => ?_
  by_cases hr : r ∈ slice3 G B k
  · rw [(slice3 G B k).up_of_mem _ _ hr, (padded G B).up_of_mem _ _ (hle hr)]
  · rw [(slice3 G B k).up_of_notMem _ _ hr]
    by_cases hr' : r ∈ padded G B
    · rw [(padded G B).up_of_mem _ _ hr']
      exact le_max_left ..
    · rw [(padded G B).up_of_notMem _ _ hr']

set_option maxHeartbeats 1600000 in
theorem detTapeFleet_emission_padded
    {K ι₀ P Z : Type} [Field K] [NumberField K] [Fintype ι₀] [Fintype Z]
    {S₀ : ι₀ → Sector} {t_top e H₀ : ℝ} {b d : ℕ}
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι₀ S₀ t_top)
    (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} [L.WindowLaws]
    {W : World L.series} {z : W.Val (fun _ => (detTapeFleet u F hs₀).work.Y)}
    (hz : W.Sees ((u.marks.pull (detTapeFleet u F hs₀).work.loc +
        (detTapeFleet u F hs₀).work.aux).read L) z)
    (i : Fin b) (g : Gal(K/ℚ)) (R : P → Prop) (G : ℕ)
    (B_band : Band) {κ₀ : ℝ} (hk : 0 < κ₀) (he : e < 1) (hw : ∀ l, 0 < weight l)
    (ha : ∀ l, R l → ∀ r, u.includesPadded (p₀ PUnit.unit l r) g
      (padded G (B_band.scale (weight l * κ₀) (mul_pos (hw l) hk))))
    {h : ℝ} (hH : h ≤ H₀)
    (hh : ∀ l d', weight l = 1 / (2 : ℝ) ^ d' →
      (Calendar.pad G).z ≤ (1 - e) ^ d' ∧ levelTop h d' ≤ t_top)
    {D : Band} (hc : tight e d (B_band.scale κ₀ hk) D) :
    Cold.Emits L W g⁻¹ J D (countAt R T) (levelTop h d)
      (fun a w => (detTapeFleet u F hs₀).out PUnit.unit (z a w) i) := by
  let ht := Alphabet.typedBefore S₀ u.f u.typed p₀ hs₀
  let V := detTapeFleet u F hs₀
  let z₀ : W.Val (fun _ => V.work.Y) := z
  have hread : W.Sees ((u.marks.pull V.work.loc + V.work.aux).read L) z₀ := hz
  rw [Test.read_add, World.sees_sup, Test.read_pull,
    World.sees_comap (.of_forall fun _ => V.work.loc)] at hread
  have haux : W.Sees ((V.work.aux.scale 1).read L) z₀ := by
    rw [Test.scale_one]
    exact hread.2
  have hb := V.ok L W z₀ haux PUnit.unit (Finset.mem_univ PUnit.unit) i
  rw [one_mul] at hb
  refine Branch.emission_any g R (Calendar.pad G) B_band hk he hw ?_ ?_ ?_ hh
    (Erdos137.Scalar.Frame.Cold.Prior.Carry.branch_lower hb hH) hc
  · intro l hl r
    rw [← hs₀ PUnit.unit l r]
    exact tape_read_mark_padded u hread.1.2 _ _ _ G (ha l hl r)
  · intro l r
    exact hread.1.2.assigns.typed (.of_forall fun _ => ht PUnit.unit l r)
  · intro l r
    exact hread.1.2.assigns.zero.map (fun _ x => Alphabet.before u.f p₀ PUnit.unit l x r)

theorem globalPackets_raw_pure
    {K Λ σ ι₀ P Z : Type} [Field K] [NumberField K] [Fintype ι₀] [Fintype Z]
    {G n b d : ℕ} [NeZero n] [NeZero b]
    {S₀ : ι₀ → Sector} {t_top e H₀ : ℝ}
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (a : History G σ) (l : Λ) :
    ((globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a).T l).Pure := by
  let M : Test K (Env.pi fun q => (coordTape init₀ passes a q).A) :=
    testPi fun q => (coordTape init₀ passes a q).marks
  have hm : M.Pure := by
    refine testPi_pure _ fun q => ?_
    simp [Tape.marks, Prior.mark, Test.Pure, Win.marker]
  exact bill_pure (globalFleet init₀ passes F₀ hs₀ a) (modrow c hc (k l) top) M hm

theorem globalPackets_raw_taps
    {K Λ σ ι₀ P Z : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles]
    [Fintype ι₀] [Fintype Z] {G n b d : ℕ} [NeZero n] [NeZero b]
    {S₀ : ι₀ → Sector} {t_top e H₀ : ℝ}
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (a : History G σ)
    (l : Λ) (κ : ℝ) (_ : 0 < κ) {s_v : FinPlace K} (L : ScaledModel s_v κ)
    (V : World L.series) (x : V.Val (fun _ => (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a).Y))
    (hx : V.Sees (((globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a).T l).read L) x)
    (u : Fin b) (j : Fin G → Fin n) :
    V.HasTapMod ((globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a).c u) top (k l)
      (fun t w => datum (m := fun _ : Fin G => n)
        ((globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a).Φ u) j (x t w)) := by
  let P_a := globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a
  let U_a := globalPage init₀ passes F₀ hs₀ a
  have hT_eq : P_a.T l = U_a.marker + outputs (modrow c hc (k l) top) U_a.typed := rfl
  rw [hT_eq, Test.read_add, World.sees_sup] at hx
  have ho := (read_outputs (modrow c hc (k l) top) U_a.typed hx.1.assigns).mp hx.2 (u, j)
  have hdat : (fun t w => datum (m := fun _ : Fin G => n) (P_a.Φ u) j (x t w)) =
      (fun t w => (modrow c hc (k l) top (u, j)).g (U_a.value (x t w))) := by
    funext t w
    change datum (m := fun _ : Fin G => n) (form U_a u) j (x t w) = U_a.value (x t w) j u
    exact Joint.single U_a u j (x t w)
  rw [hdat]
  exact ho

end GenericEmissionAndTaps

section GridEmissionAndRawPacketShift

variable {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
  [IsGalois ℚ E] {X Z M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
  {V U : J_sym → Actual E} {fee : J_sym → ℝ}
  {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
  {A : Arrangement hζ V U fee D_leaf} {n_coord G m₁ n_kit : ℕ}
  {C_alloc C₀ : ℝ} {D_alloc : ℕ} {T_supp : Finset (FinPlace E)}
  {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
  (P : GridPassEnv B)

private theorem band_scale_scale (B_band : Band) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (B_band.scale a ha).scale b hb = B_band.scale (b * a) (mul_pos hb ha) := by
  ext <;> simp [Band.scale, mul_assoc]

set_option maxHeartbeats 2400000 in
theorem globalPackets_jointPasses_raw_emits
    [Profiles] [DecidableEq J_sym] [Nonempty (Parts X Z)]
    [NeZero n_kit] [NeZero (r₄Card J_sym n_coord)]
    {Λ : Type} {d₀ d_kit : ℕ}
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Cell X) Z n_kit d_kit C_kit ε_kit)
    (hz_eq : Z + 1 = 2 ^ d₀)
    {e_c H_f : ℝ}
    (hN : Narrow (etaCirc G) (maxDepth (Bool × Cell X) Z d₀))
    (hηe : etaCirc G ≤ e_c) (he_lt : e_c < 1)
    (F_single : Factory E (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) PUnit.{1} n_kit e_c
      (fun _ => H_f) portion (fun l _ => partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN l)
      0 Finset.univ (partsJ X Z d₀ (etaCirc G) hz_eq hN))
    (top : ℝ) (h_top_Hf : top ≤ H_f)
    (h_top_em : levelTop top (partsDepthBound X Z) ≤ B.t_top)
    (h_pad : (Calendar.pad G).z ≤ (1 - e_c) ^ partsDepthBound X Z)
    (a₀ b₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ)
    (c : Fin n_kit → Cut)
    (hcJ : ∀ u, (c u).J = partsJ X Z d₀ (etaCirc G) hz_eq hN)
    (k : Λ → ℕ) (ω base0 : ℝ)
    (D₀ : ℝ) (r_menu : (E →+* ℂ) → ℝ) (hr_menu : ∀ τ, 0 < r_menu τ)
    {B_sw cap : ℝ}
    (s : SweepScale (markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
      (GridPassEnv.tauFill (B := B)) P.bandFill_bound P.bandFill_sep r_menu hr_menu) k B_sw top cap)
    (hv_p : s.v.resPrime = B.p none) :
    let Cf := markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
      (GridPassEnv.tauFill (B := B)) P.bandFill_bound P.bandFill_sep r_menu hr_menu
    let S₀ : Parts X Z × Fin n_kit → Sector :=
      fun p => partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN p.1
    let init₀ := multiLeafInitTape r_kit (partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN) B.t_top a₀ b₀
    let F₀ := fun _ : Fin G → Fin (r₄Card J_sym n_coord) => F_single
    let hs₀ : ∀ q l i, S₀ (pairProj (Parts X Z) n_kit q l i) =
        (fun l _ => partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN l) l i :=
      fun _ _ _ => rfl
    let hc : ∀ u, partsJ X Z d₀ (etaCirc G) hz_eq hN ≤ (c u).J := fun u => (hcJ u).ge
    let P_fn := globalPackets init₀ P.jointPasses F₀ hs₀ c hc k top ω base0
    ∀ (a : History G (Fin m₁)) (l : Λ) (κ : ℝ), 0 < κ →
      ∀ (L : ScaledModel s.v κ) (V_w : World L.series) (x_w : V_w.Val (fun _ => (P_fn a).Y)),
        V_w.Sees (((P_fn a).T l).read L) x_w →
        ∀ (u : Fin n_kit) (t : ℝ), t ∈ Set.Icc 0 top →
        ∀ (q : β_fill G (Fin m₁) (fillerCount A B.a_yg)), q ∈ Cf.R.U →
        ∀ (r_sl : α_fill E A.m), r_sl ∈ Cf.R.slots q →
        ∀ (j : Fin G → Fin (r₄Card J_sym n_coord)),
          0 < (Cf.ledger a).q q r_sl (j (Cf.R.pos q)) →
          Cold.Emits L V_w (Cf.R.τ q r_sl) ((P_fn a).c u).J
            (Cold.physical s.v.resPrime (Cf.R.shift q) (Cf.R.D q r_sl))
            ((Cf.ledger a).q q r_sl (j (Cf.R.pos q))) t
            (fun t_w w => datum (m := fun _ : Fin G => r₄Card J_sym n_coord)
              ((P_fn a).Φ u) j (x_w t_w w)) := by
  intro Cf S₀ init₀ F₀ hs₀ hc P_fn a l κ _ L V_w x_w hx u t ht q _ r_sl hr_sl j hpos
  let U_a := globalPage init₀ P.jointPasses F₀ hs₀ a
  let T_j := coordTape init₀ P.jointPasses a j
  let V_j := detTapeFleet T_j (F₀ j) hs₀
  have hx_mark : V_w.Sees (U_a.marker.read L) x_w := by
    have hT_eq : (P_fn a).T l = U_a.marker + outputs (modrow c hc (k l) top) U_a.typed := rfl
    rw [hT_eq, Test.read_add, World.sees_sup] at hx
    exact hx.1
  have hmark_eq : U_a.marker =
      testPi fun q' =>
        (coordTape init₀ P.jointPasses a q').marks.pull
            (detTapeFleet (coordTape init₀ P.jointPasses a q') (F₀ q') hs₀).work.loc +
          (detTapeFleet (coordTape init₀ P.jointPasses a q') (F₀ q') hs₀).work.aux := by
    change (testPi fun q' => (coordTape init₀ P.jointPasses a q').marks).pull
        (globalFleet init₀ P.jointPasses F₀ hs₀ a).work.loc +
        testPi (fun q' => (detTapeFleet (coordTape init₀ P.jointPasses a q') (F₀ q') hs₀).work.aux) = _
    simp only [testPi, map_sum, map_add, Finset.sum_add_distrib]
    refine congrArg (· + _) (Finset.sum_congr rfl fun q' _ => ?_)
    exact (test_pull_pull (localPi (fun q'' => (coordTape init₀ P.jointPasses a q'').A) q')
        (globalFleet init₀ P.jointPasses F₀ hs₀ a).work.loc _).trans
      ((test_pull_congr _ _ rfl _).trans
        (test_pull_pull (detTapeFleet (coordTape init₀ P.jointPasses a q') (F₀ q') hs₀).work.loc
          (localPi (fun q'' =>
            (detTapeFleet (coordTape init₀ P.jointPasses a q'') (F₀ q'') hs₀).work.env) q') _).symm)
  rw [hmark_eq] at hx_mark
  have hz_j : V_w.Sees ((T_j.marks.pull V_j.work.loc + V_j.work.aux).read L)
      (fun t_w w => x_w t_w w j) :=
    (sees_testPi (L := L)).mp hx_mark j
  have hdat_eq : (fun t_w w => datum (m := fun _ : Fin G => r₄Card J_sym n_coord)
      ((P_fn a).Φ u) j (x_w t_w w)) =
      (fun t_w w => V_j.out PUnit.unit (x_w t_w w j) u) := by
    funext t_w w
    exact Joint.single U_a u j (x_w t_w w)
  have hc_eq : ((P_fn a).c u).J = partsJ X Z d₀ (etaCirc G) hz_eq hN := hcJ u
  rw [hdat_eq, hc_eq]
  have hw_pos : ∀ y : Parts X Z, 0 < portion y := portion_pos
  have h_ec_pos : 0 ≤ 1 - e_c := sub_nonneg.mpr he_lt.le
  have hh_em : ∀ (y : Parts X Z) (d' : ℕ), portion y = 1 / (2 : ℝ) ^ d' →
      (Calendar.pad G).z ≤ (1 - e_c) ^ d' ∧ levelTop t d' ≤ B.t_top := by
    intro y d' hpow
    have hd_le : d' ≤ partsDepthBound X Z := portion_depth_le_partsDepthBound y hpow
    refine ⟨h_pad.trans (pow_le_pow_of_le_one h_ec_pos (by linarith only [hηe, etaCirc_pos G]) hd_le), ?_⟩
    have hlt1 : levelTop t d' ≤ levelTop top d' := by
      unfold levelTop
      exact mul_le_mul_of_nonneg_left ht.2 (pow_nonneg (by norm_num) d')
    have hlt2 : levelTop top d' ≤ levelTop top (partsDepthBound X Z) := by
      unfold levelTop
      have h3 : (3 : ℝ) ^ d' ≤ (3 : ℝ) ^ partsDepthBound X Z :=
        pow_le_pow_right₀ (by norm_num) hd_le
      exact mul_le_mul_of_nonneg_right h3 (ht.1.trans ht.2)
    exact (hlt1.trans hlt2).trans h_top_em
  have ht_Hf : t ≤ H_f := ht.2.trans h_top_Hf
  have ht_top_eq : levelTop t 0 = t := by simp [levelTop]
  rcases q with ⟨r_row, z_cand⟩ | ⟨r_row, idx⟩
  · have hr_in : r_sl ∈ Finset.univ.image Sum.inl := by simpa [Cf, markedFill] using hr_sl
    rcases Finset.mem_image.mp hr_in with ⟨⟨g_aut, x_band⟩, _, rfl⟩
    have ha_eq : a r_row = some z_cand := by
      cases ha_r : a r_row with
      | none =>
        change (Option.elim (a r_row) 0 (Cf.ask (.inl (r_row, z_cand)))) (.inl (g_aut, x_band)) (j r_row) > 0 at hpos
        rw [ha_r] at hpos
        simp at hpos
      | some z' =>
        change (Option.elim (a r_row) 0 (Cf.ask (.inl (r_row, z_cand)))) (.inl (g_aut, x_band)) (j r_row) > 0 at hpos
        rw [ha_r] at hpos
        dsimp only [Option.elim_some, Cf, markedFill] at hpos
        split_ifs at hpos with hz_eq'
        · subst hz_eq'; rfl
        · omega
    have hask_pos : 0 < asks A B.e_rk (g_aut, x_band) (j r_row) := by
      change (Option.elim (a r_row) 0 (Cf.ask (.inl (r_row, z_cand)))) (.inl (g_aut, x_band)) (j r_row) > 0 at hpos
      rw [ha_eq] at hpos
      simpa [Cf, markedFill] using hpos
    have hsym_ne : symOf B.e_rk (j r_row) ≠ 0 :=
      fun hz0 => hask_pos.ne' (symOf_asks_zero A B.e_rk hz0 (g_aut, x_band))
    have hsym_pos : 0 < (symOf B.e_rk (j r_row)).val :=
      Nat.pos_of_ne_zero (fun h0 => hsym_ne (Fin.ext h0))
    let j_s : Fin (Fintype.card J_sym) := ⟨(symOf B.e_rk (j r_row)).val - 1, by
      have hlt := (symOf B.e_rk (j r_row)).isLt
      omega⟩
    have hsym_succ : symOf B.e_rk (j r_row) = j_s.succ := Fin.ext (by
      change (symOf B.e_rk (j r_row)).val = ((symOf B.e_rk (j r_row)).val - 1) + 1
      omega)
    have hq_count : (Cf.ledger a).q (.inl (r_row, z_cand)) (.inl (g_aut, x_band)) (j r_row) =
        countAt (fun y : Parts X Z => x_band ∈ symActive A y g_aut j_s.succ) Finset.univ := by
      change (Option.elim (a r_row) 0 (Cf.ask (.inl (r_row, z_cand)))) (.inl (g_aut, x_band)) (j r_row) = _
      rw [ha_eq]
      simp only [Option.elim_some, Cf, markedFill, ↓reduceIte]
      exact asks_eq_countAt A B.e_rk hsym_succ g_aut x_band
    have hband_eq : (A.m.band x_band).scale
        (Real.exp (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r_row, z_cand))))
        (Real.exp_pos _) =
        Cold.physical s.v.resPrime (Cf.R.shift (.inl (r_row, z_cand)))
          (Cf.R.D (.inl (r_row, z_cand)) (.inl (g_aut, x_band))) := by
      change (A.m.band x_band).scale
          (Real.exp (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r_row, z_cand))))
          (Real.exp_pos _) =
        ((A.m.band x_band).scale (P.J₀.band (r_row, z_cand)).lo (P.J₀.band (r_row, z_cand)).pos).scale
          ((s.v.resPrime.val : ℝ) ^ P.J₀.shift (r_row, z_cand))
          (pow_pos (zero_lt_one.trans (prime_gt s.v.resPrime)) _)
      rw [band_scale_scale]
      congr 1
      rw [hv_p, P.hJ_pos (r_row, z_cand)]
    have hem := detTapeFleet_emission_padded T_j (F₀ j) hs₀ hz_j u g_aut
      (fun y : Parts X Z => x_band ∈ symActive A y g_aut j_s.succ) G
      (A.m.band x_band) (Real.exp_pos (P.x_pos (candidate G m₁ (fillerCount A B.a_yg) (r_row, z_cand))))
      he_lt hw_pos
      (fun y hy _i_k => P.jointPasses_includes_active init₀ a j ha_eq hsym_succ y _i_k g_aut hy)
      ht_Hf hh_em
      (D := Cold.physical s.v.resPrime (Cf.R.shift (.inl (r_row, z_cand)))
        (Cf.R.D (.inl (r_row, z_cand)) (.inl (g_aut, x_band))))
      (by
        rw [← hband_eq]
        exact tight_root e_c _)
    rw [ht_top_eq] at hem
    change Cold.Emits L V_w g_aut⁻¹ (partsJ X Z d₀ (etaCirc G) hz_eq hN)
      (Cold.physical s.v.resPrime (Cf.R.shift (.inl (r_row, z_cand)))
        (Cf.R.D (.inl (r_row, z_cand)) (.inl (g_aut, x_band))))
      ((Cf.ledger a).q (.inl (r_row, z_cand)) (.inl (g_aut, x_band)) (j r_row)) t _
    rw [hq_count]
    exact hem
  · have hr_in : r_sl ∈ ({Sum.inr PUnit.unit} : Finset (α_fill E A.m)) := by
      simpa [Cf, markedFill] using hr_sl
    rw [Finset.mem_singleton] at hr_in
    subst hr_in
    have ha_exists : ∃ z', a r_row = some z' := by
      cases ha_r : a r_row with
      | none =>
        change (Option.elim (a r_row) 0 (Cf.ask (.inr (r_row, idx)))) (.inr PUnit.unit) (j r_row) > 0 at hpos
        rw [ha_r] at hpos
        simp at hpos
      | some z' => exact ⟨z', rfl⟩
    obtain ⟨z', ha_eq⟩ := ha_exists
    have hq_count : (Cf.ledger a).q (.inr (r_row, idx)) (.inr PUnit.unit) (j r_row) =
        countAt (fun y : Parts X Z => y = ((eFiller A B.a_yg).symm idx).2.1) Finset.univ := by
      have h1 : (Cf.ledger a).q (.inr (r_row, idx)) (.inr PUnit.unit) (j r_row) = 1 := by
        change (Option.elim (a r_row) 0 (Cf.ask (.inr (r_row, idx)))) (.inr PUnit.unit) (j r_row) = 1
        rw [ha_eq]
        rfl
      have h2 : countAt (fun y : Parts X Z => y = ((eFiller A B.a_yg).symm idx).2.1) Finset.univ = 1 := by
        rw [countAt, Finset.card_eq_one]
        exact ⟨((eFiller A B.a_yg).symm idx).2.1, by ext y; simp⟩
      exact h1.trans h2.symm
    let y₀ : Parts X Z := ((eFiller A B.a_yg).symm idx).2.1
    let g₀ : Gal(E/ℚ) := ((eFiller A B.a_yg).symm idx).2.2.1
    have hband_eq : (P.bandFill (r_row, idx)).scale
        (((B.p none).val : ℝ) ^ P.shiftFill (r_row, idx))
        (pow_pos (by exact_mod_cast (B.p none).property.pos) _) =
        Cold.physical s.v.resPrime (Cf.R.shift (.inr (r_row, idx)))
          (Cf.R.D (.inr (r_row, idx)) (.inr PUnit.unit)) := by
      change (P.bandFill (r_row, idx)).scale
          (((B.p none).val : ℝ) ^ P.shiftFill (r_row, idx)) _ =
        (P.bandFill (r_row, idx)).scale ((s.v.resPrime.val : ℝ) ^ P.shiftFill (r_row, idx)) _
      congr 1
      rw [hv_p]
    have hem := detTapeFleet_emission_padded T_j (F₀ j) hs₀ hz_j u g₀
      (fun y : Parts X Z => y = y₀) G
      (P.bandFill (r_row, idx))
      (pow_pos (show (0 : ℝ) < (B.p none).val by exact_mod_cast (B.p none).property.pos) (P.shiftFill (r_row, idx)))
      he_lt hw_pos
      (fun y hy i_k => by
        subst hy
        exact P.jointPasses_includes_filler init₀ a j ha_eq idx i_k)
      ht_Hf hh_em
      (D := Cold.physical s.v.resPrime (Cf.R.shift (.inr (r_row, idx)))
        (Cf.R.D (.inr (r_row, idx)) (.inr PUnit.unit)))
      (by
        rw [← hband_eq]
        exact tight_root e_c _)
    rw [ht_top_eq] at hem
    have hτ_eq : Cf.R.τ (.inr (r_row, idx)) (.inr PUnit.unit) = g₀⁻¹ := rfl
    change Cold.Emits L V_w (Cf.R.τ (.inr (r_row, idx)) (.inr PUnit.unit)) (partsJ X Z d₀ (etaCirc G) hz_eq hN)
      (Cold.physical s.v.resPrime (Cf.R.shift (.inr (r_row, idx)))
        (Cf.R.D (.inr (r_row, idx)) (.inr PUnit.unit)))
      ((Cf.ledger a).q (.inr (r_row, idx)) (.inr PUnit.unit) (j r_row)) t _
    rw [hτ_eq, hq_count]
    exact hem

/-- Sum of `basisSum E τ` over all complex embeddings `τ : E →+* ℂ`. -/
def basisSumSup (E : Type) [Field E] [NumberField E] : ℝ :=
  ∑ τ : E →+* ℂ, basisSum E τ

theorem basisSum_le_basisSumSup {E : Type} [Field E] [NumberField E] (τ : E →+* ℂ) :
    basisSum E τ ≤ basisSumSup E :=
  Finset.single_le_sum (fun τ' _ => basisSum_nonneg E τ') (Finset.mem_univ τ)

theorem basisSumSup_nonneg (E : Type) [Field E] [NumberField E] :
    0 ≤ basisSumSup E :=
  Finset.sum_nonneg fun τ _ => basisSum_nonneg E τ

/-- Chosen archimedean coordinate constant from `within_of_norm_bound`. -/
def coordArchConst (E : Type) [Field E] [NumberField E] : ℝ :=
  (within_of_norm_bound (K := E)).choose

theorem one_le_coordArchConst (E : Type) [Field E] [NumberField E] :
    1 ≤ coordArchConst E :=
  (within_of_norm_bound (K := E)).choose_spec.1

private theorem amount_nonneg {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (T : Finset (FinPlace K)) (n d a b : ℕ) :
    0 ≤ Pool.amount v T n d a b := by
  unfold Pool.amount Shear.unitWidth
  have hmod : (1 : ℝ) ≤ Pool.modulus v T a b := by exact_mod_cast Pool.modulus_pos v T a b
  have hlogm : 0 ≤ Real.log (Pool.modulus v T a b) := Real.log_nonneg hmod
  have hvp : (1 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
  have hlogp : 0 ≤ Real.log (v.resPrime.val : ℝ) := Real.log_nonneg hvp
  positivity

set_option maxHeartbeats 2400000 in
def globalPackets_jointPasses_rawPacketShift
    [Profiles] [DecidableEq J_sym] [Nonempty (Parts X Z)]
    [NeZero n_kit] [NeZero (r₄Card J_sym n_coord)]
    {Λ : Type} {d₀ d_kit : ℕ}
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Cell X) Z n_kit d_kit C_kit ε_kit)
    (hz_eq : Z + 1 = 2 ^ d₀)
    {e_c H_f : ℝ}
    (hN : Narrow (etaCirc G) (maxDepth (Bool × Cell X) Z d₀))
    (hηe : etaCirc G ≤ e_c) (he_lt : e_c < 1)
    (F_single : Factory E (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) PUnit.{1} n_kit e_c
      (fun _ => H_f) portion (fun l _ => partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN l)
      0 Finset.univ (partsJ X Z d₀ (etaCirc G) hz_eq hN))
    (hFb : F_single.b = RingOfIntegers.basis E)
    (top : ℝ) (h_top_Hf : top ≤ H_f)
    (h_top_em : levelTop top (partsDepthBound X Z) ≤ B.t_top)
    (h_pad : (Calendar.pad G).z ≤ (1 - e_c) ^ partsDepthBound X Z)
    {R_p : ℝ} (hRp_nn : 0 ≤ R_p)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    (a₀ b₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ)
    (c : Fin n_kit → Cut)
    (hcJ : ∀ u, (c u).J = partsJ X Z d₀ (etaCirc G) hz_eq hN)
    (k : Λ → ℕ) (ω base0 : ℝ)
    (hω_pos : 0 < ω) (hω_eq : (partsJ X Z d₀ (etaCirc G) hz_eq hN).mass = ω)
    (D₀ : ℝ) (r_menu : (E →+* ℂ) → ℝ) (hr_menu : ∀ τ, 0 < r_menu τ)
    {B_sw cap Δ₀ : ℝ}
    (s : SweepScale (markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
      (GridPassEnv.tauFill (B := B)) P.bandFill_bound P.bandFill_sep r_menu hr_menu) k B_sw top cap)
    (hv_p : s.v.resPrime = B.p none)
    (a : History G (Fin m₁))
    (h_small_exp : ∀ (τ : E →+* ℂ) (q : Fin G → Fin (r₄Card J_sym n_coord)),
      Real.log (2 * max 1 (basisSum E τ)) +
        Pool.amount v_kit T_kit n_kit (Pool.denom (Bool × Cell X) Z * d_kit)
          (Pool.denom (Bool × Cell X) Z * a₀ q) (Pool.denom (Bool × Cell X) Z * b₀ q) +
        (Fintype.card (Parts X Z) : ℝ) *
          Real.log (coordArchConst E * (max 1 C_kit + (G : ℝ) *
            (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
              (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
              (Real.exp R_p * basisSumSup E)))) +
        (F_single.D PUnit.unit).width F_single.b (fun _ => 0) F_single.ℓ ≤
      Δ₀ / (Module.finrank ℚ E : ℝ) + Real.log (r_menu τ) +
        ∑ r : Fin G, discount (rkCard J_sym n_coord) D₀ (q r)) :
    let Cf := markedFill A B.e_rk D₀ P.J₀ P.shiftFill P.bandFill
      (GridPassEnv.tauFill (B := B)) P.bandFill_bound P.bandFill_sep r_menu hr_menu
    let S₀ : Parts X Z × Fin n_kit → Sector :=
      fun p => partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN p.1
    let init₀ := multiLeafInitTape r_kit (partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN) B.t_top a₀ b₀
    let F₀ := fun _ : Fin G → Fin (r₄Card J_sym n_coord) => F_single
    let hs₀ : ∀ q l i, S₀ (pairProj (Parts X Z) n_kit q l i) =
        (fun l _ => partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN l) l i :=
      fun _ _ _ => rfl
    let hc : ∀ u, partsJ X Z d₀ (etaCirc G) hz_eq hN ≤ (c u).J := fun u => (hcJ u).ge
    RawPacketShift Cf k (globalPackets init₀ P.jointPasses F₀ hs₀ c hc k top ω base0) s a Δ₀ := by
  intro Cf S₀ init₀ F₀ hs₀ hc
  let P_fn := globalPackets init₀ P.jointPasses F₀ hs₀ c hc k top ω base0
  let E_max : ℝ := ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
    (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
    (Real.exp R_p * basisSumSup E)
  have hE_nn : 0 ≤ E_max :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_pos _).le _))
      (mul_nonneg (Real.exp_pos _).le (basisSumSup_nonneg E))
  have hC_ge : 1 ≤ coordArchConst E := one_le_coordArchConst E
  have hCb_spec := (within_of_norm_bound (K := E)).choose_spec.2
  refine {
    pure := globalPackets_raw_pure init₀ P.jointPasses F₀ hs₀ c hc k top ω base0 a
    mass := fun u => by
      simpa [P_fn, globalPackets] using (congrArg Sector.mass (hcJ u)).trans hω_eq
    pos := hω_pos
    X := fun q => (detTapeFleet (coordTape init₀ P.jointPasses a q) (F₀ q) hs₀).work.Y
    fin := fun _ => Fintype.ofFinite _
    ne := fun q => (detTapeFleet (coordTape init₀ P.jointPasses a q) (F₀ q) hs₀).work.ne
    e := Equiv.refl _
    z := fun u q t =>
      (detTapeFleet (coordTape init₀ P.jointPasses a q) (F₀ q) hs₀).out PUnit.unit t u
    value := fun u j x => by
      change datum (m := fun _ : Fin G => r₄Card J_sym n_coord)
          (form (globalPage init₀ P.jointPasses F₀ hs₀ a) u) j x =
        (globalPage init₀ P.jointPasses F₀ hs₀ a).value x j u
      exact Joint.single (globalPage init₀ P.jointPasses F₀ hs₀ a) u j x
    small := fun u τ q t => by
      let A_q : ℝ := Pool.amount v_kit T_kit n_kit (Pool.denom (Bool × Cell X) Z * d_kit)
        (Pool.denom (Bool × Cell X) Z * a₀ q) (Pool.denom (Bool × Cell X) Z * b₀ q)
      have hAq_nn : 0 ≤ A_q := amount_nonneg v_kit T_kit n_kit _ _ _
      let C_tail : ℝ := Real.log (coordArchConst E * (max 1 C_kit + (G : ℝ) * E_max))
      have hC_tail_nn : 0 ≤ C_tail := by
        refine Real.log_nonneg ?_
        have hm1 : 1 ≤ max 1 C_kit + (G : ℝ) * E_max := by linarith only [le_max_left (1 : ℝ) C_kit, mul_nonneg (Nat.cast_nonneg G) hE_nn]
        exact one_le_mul_of_one_le_of_one_le hC_ge hm1
      let Y_q : Parts X Z → ℝ := fun y =>
        portion y * A_q + Real.log |(B.coordProd a q y : ℝ)| + C_tail
      have hY_nn : ∀ y : Parts X Z, 0 ≤ Y_q y := fun y => by
        have hp_nn : 0 ≤ portion y * A_q := mul_nonneg (portion_pos y).le hAq_nn
        have hcp1 : (1 : ℝ) ≤ |(B.coordProd a q y : ℝ)| := by
          exact_mod_cast Int.one_le_abs (Int.natAbs_pos.mp (B.coordProd_natAbs_pos a q y))
        exact add_nonneg (add_nonneg hp_nn (Real.log_nonneg hcp1)) hC_tail_nn
      have hy_within : ∀ (y : Parts X Z) (x : (coordTape init₀ P.jointPasses a q).X) (i_k : Fin n_kit),
          Within (F₀ q).b (Y_q y) ((coordTape init₀ P.jointPasses a q).f (pairProj (Parts X Z) n_kit PUnit.unit y i_k) x) := by
        intro y x i_k
        let W_y : ℝ := portion y * A_q + Real.log |(B.coordProd a q y : ℝ)| +
          Real.log (max 1 C_kit + (G : ℝ) * E_max)
        have hnorm : ∀ τ' : E →+* ℂ,
            ‖τ' (((coordTape init₀ P.jointPasses a q).f (y, i_k) x : 𝓞 E) : E)‖ ≤ Real.exp W_y := by
          intro τ'
          have hinit_n : ∀ x₀ : (init₀ q).X,
              ‖τ' ((init₀ q).f (y, i_k) x₀)‖ ≤ C_kit * Real.exp (portion y * A_q) :=
            fun x₀ => multiLeafInitTape_norm_le r_kit (partsLeafSectors X Z d₀ (etaCirc G) hz_eq hN)
              B.t_top a₀ b₀ q y i_k x₀ τ'
          have hct := P.coordTape_f_norm_le hRp_nn hR_s hR_a init₀ a q y i_k τ' hinit_n x
          have hprod_pos : 0 < |(B.coordProd a q y : ℝ)| := by
            have h1 : (1 : ℝ) ≤ |(B.coordProd a q y : ℝ)| := by
              exact_mod_cast Int.one_le_abs (Int.natAbs_pos.mp (B.coordProd_natAbs_pos a q y))
            linarith
          have hsum_exp : C_kit * Real.exp (portion y * A_q) + (G : ℝ) *
              (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
                (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
                (Real.exp R_p * basisSum E τ')) ≤
              Real.exp (portion y * A_q) * (max 1 C_kit + (G : ℝ) * E_max) := by
            have hexp1 : (1 : ℝ) ≤ Real.exp (portion y * A_q) :=
              Real.one_le_exp (mul_nonneg (portion_pos y).le hAq_nn)
            have hE_le : ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
                (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
                (Real.exp R_p * basisSum E τ') ≤ E_max := by
              dsimp only [E_max]
              gcongr
              exact basisSum_le_basisSumSup τ'
            calc C_kit * Real.exp (portion y * A_q) + (G : ℝ) * _
                ≤ max 1 C_kit * Real.exp (portion y * A_q) + (G : ℝ) * E_max := by
                  gcongr
                  exact le_max_right 1 C_kit
              _ ≤ Real.exp (portion y * A_q) * max 1 C_kit +
                    Real.exp (portion y * A_q) * ((G : ℝ) * E_max) := by
                  rw [mul_comm (max 1 C_kit)]
                  exact add_le_add le_rfl (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg G) hE_nn) hexp1)
              _ = Real.exp (portion y * A_q) * (max 1 C_kit + (G : ℝ) * E_max) := by ring
          have hm_pos : 0 < max 1 C_kit + (G : ℝ) * E_max := by
            linarith only [le_max_left (1 : ℝ) C_kit, mul_nonneg (Nat.cast_nonneg G) hE_nn]
          calc ‖τ' (((coordTape init₀ P.jointPasses a q).f (y, i_k) x : 𝓞 E) : E)‖
              ≤ |(B.coordProd a q y : ℝ)| *
                  (Real.exp (portion y * A_q) * (max 1 C_kit + (G : ℝ) * E_max)) :=
                hct.trans (mul_le_mul_of_nonneg_left hsum_exp (abs_nonneg _))
            _ = Real.exp (Real.log |(B.coordProd a q y : ℝ)|) *
                  (Real.exp (portion y * A_q) * Real.exp (Real.log (max 1 C_kit + (G : ℝ) * E_max))) := by
                rw [Real.exp_log hprod_pos, Real.exp_log hm_pos]
            _ = Real.exp W_y := by
                rw [← Real.exp_add, ← Real.exp_add]
                congr 1; dsimp only [W_y]; ring
        have hw := hCb_spec ((coordTape init₀ P.jointPasses a q).f (y, i_k) x) W_y hnorm
        have hY_eq : Y_q y = Real.log (coordArchConst E) + W_y := by
          have hm_pos : 0 < max 1 C_kit + (G : ℝ) * E_max := by
            linarith only [le_max_left (1 : ℝ) C_kit, mul_nonneg (Nat.cast_nonneg G) hE_nn]
          have hc_pos : 0 < coordArchConst E := lt_of_lt_of_le zero_lt_one hC_ge
          dsimp only [Y_q, W_y, C_tail]
          rw [Real.log_mul hc_pos.ne' hm_pos.ne']
          ring
        change Within F_single.b (Y_q y) ((coordTape init₀ P.jointPasses a q).f (y, i_k) x)
        rw [hFb, hY_eq]
        exact hw
      have hout := detTapeFleet_out_norm_le (coordTape init₀ P.jointPasses a q) (F₀ q) hs₀ hFb
        hY_nn hy_within t u τ
      have hsum_Y : (∑ y ∈ Finset.univ, Y_q y) ≤
          A_q + (∑ r : Fin G, Cf.credit a r (q r)) / (Module.finrank ℚ E : ℝ) +
            (Fintype.card (Parts X Z) : ℝ) * C_tail := by
        dsimp only [Y_q]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          Erdos137.Up.portions (Bool × Cell X) Z, one_mul, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have hcred : ∑ y : Parts X Z, Real.log |(B.coordProd a q y : ℝ)| ≤
            (∑ r : Fin G, Cf.credit a r (q r)) / (Module.finrank ℚ E : ℝ) := by
          have hdeg_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
            exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
          rw [le_div_iff₀ hdeg_pos, mul_comm]
          exact P.sum_log_coordProd_le_credit D₀ r_menu hr_menu a q
        linarith only [hcred]
      have hscale_prod :
          (∏ r : Fin G, Cf.scale a τ r (q r)) =
            Real.exp ((∑ r : Fin G, discount (rkCard J_sym n_coord) D₀ (q r)) +
              (∑ r : Fin G, Cf.credit a r (q r)) / (Module.finrank ℚ E : ℝ)) := by
        have hpt : ∀ r : Fin G, Cf.scale a τ r (q r) =
            Real.exp (discount (rkCard J_sym n_coord) D₀ (q r) +
              Cf.credit a r (q r) / (Module.finrank ℚ E : ℝ)) :=
          fun r => rfl
        simp_rw [hpt, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.sum_div]
      have hbasis_pos : 0 < 2 * max 1 (basisSum E τ) := by
        linarith only [le_max_left (1 : ℝ) (basisSum E τ)]
      have hF_width : ((F₀ q).D PUnit.unit).width (F₀ q).b (fun _ => 0) (F₀ q).ℓ =
          (F_single.D PUnit.unit).width F_single.b (fun _ => 0) F_single.ℓ := rfl
      have hnorm_rhs :
          2 * ‖τ (((detTapeFleet (coordTape init₀ P.jointPasses a q) (F₀ q) hs₀).out PUnit.unit t u : 𝓞 E) : E)‖ ≤
            Real.exp (Δ₀ / (Module.finrank ℚ E : ℝ)) *
              size (m := fun _ : Fin G => r₄Card J_sym n_coord) Cf.r (Cf.scale a) τ q := by
        have hexp_all :
            Real.log (2 * max 1 (basisSum E τ)) + (∑ y ∈ Finset.univ, Y_q y) +
              ((F₀ q).D PUnit.unit).width (F₀ q).b (fun _ => 0) (F₀ q).ℓ ≤
            Δ₀ / (Module.finrank ℚ E : ℝ) + Real.log (r_menu τ) +
              (∑ r : Fin G, discount (rkCard J_sym n_coord) D₀ (q r)) +
              (∑ r : Fin G, Cf.credit a r (q r)) / (Module.finrank ℚ E : ℝ) := by
          have hs := h_small_exp τ q
          rw [hF_width]
          linarith only [hs, hsum_Y]
        calc 2 * ‖τ (((detTapeFleet (coordTape init₀ P.jointPasses a q) (F₀ q) hs₀).out PUnit.unit t u : 𝓞 E) : E)‖
            ≤ 2 * (basisSum E τ * Real.exp ((∑ y ∈ Finset.univ, Y_q y) +
                ((F₀ q).D PUnit.unit).width (F₀ q).b (fun _ => 0) (F₀ q).ℓ)) :=
              mul_le_mul_of_nonneg_left hout (by norm_num)
          _ ≤ (2 * max 1 (basisSum E τ)) * Real.exp ((∑ y ∈ Finset.univ, Y_q y) +
                ((F₀ q).D PUnit.unit).width (F₀ q).b (fun _ => 0) (F₀ q).ℓ) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_right 1 (basisSum E τ)) (by norm_num))
                (Real.exp_pos _).le
          _ = Real.exp (Real.log (2 * max 1 (basisSum E τ)) + (∑ y ∈ Finset.univ, Y_q y) +
                ((F₀ q).D PUnit.unit).width (F₀ q).b (fun _ => 0) (F₀ q).ℓ) := by
              conv_lhs =>
                rw [← Real.exp_log hbasis_pos, ← Real.exp_add]
              rw [add_assoc]
          _ ≤ Real.exp (Δ₀ / (Module.finrank ℚ E : ℝ) + Real.log (r_menu τ) +
                ((∑ r : Fin G, discount (rkCard J_sym n_coord) D₀ (q r)) +
                  (∑ r : Fin G, Cf.credit a r (q r)) / (Module.finrank ℚ E : ℝ))) :=
              Real.exp_le_exp.mpr (by linarith only [hexp_all])
          _ = Real.exp (Δ₀ / (Module.finrank ℚ E : ℝ)) *
                (r_menu τ * ∏ r : Fin G, Cf.scale a τ r (q r)) := by
              rw [add_assoc (Δ₀ / _), Real.exp_add, Real.exp_add, Real.exp_log (hr_menu τ), hscale_prod]
          _ = Real.exp (Δ₀ / (Module.finrank ℚ E : ℝ)) *
                size (m := fun _ : Fin G => r₄Card J_sym n_coord) Cf.r (Cf.scale a) τ q := rfl
      linarith only [hnorm_rhs]
    emits := globalPackets_jointPasses_raw_emits P r_kit hz_eq hN hηe he_lt F_single top h_top_Hf
      h_top_em h_pad a₀ b₀ c hcJ k ω base0 D₀ r_menu hr_menu s hv_p a
    taps := fun l κ hκ L V_w x_w hx u j =>
      globalPackets_raw_taps init₀ P.jointPasses F₀ hs₀ c hc k top ω base0 a l κ hκ L V_w x_w hx u j
  }

end GridEmissionAndRawPacketShift

end RawPacketShiftSection

/-! ## Section 3: `Grouping` Alignment with `multiLeaf_var_page` and `LowerStart` -/

section LowerStartAlignment

open Erdos137.Scalar.Frame.Cold.Prior.Output Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Carry

private theorem eqRec_fleet_work {K X P Q : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] {n₀ : ℕ} {A : Env X} {x : Q → P → X → Vec K n₀}
    {e : ℝ} {H : Q → ℝ} {weight : P → ℝ} {I : P → Fin n₀ → Sector}
    {d : ℕ} {T_s : Finset P} {J : Sector} {s₁ s₂ : Finset Q} (hs : s₁ = s₂)
    (G_fl : Fleet A x e H weight I d T_s J s₁) :
    (hs ▸ G_fl).work = G_fl.work := by
  subst hs
  rfl

private theorem eqRec_fleet_out {K X P Q : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] {n₀ : ℕ} {A : Env X} {x : Q → P → X → Vec K n₀}
    {e : ℝ} {H : Q → ℝ} {weight : P → ℝ} {I : P → Fin n₀ → Sector}
    {d : ℕ} {T_s : Finset P} {J : Sector} {s₁ s₂ : Finset Q} (hs : s₁ = s₂)
    (G_fl : Fleet A x e H weight I d T_s J s₁) (q : Q) (y : G_fl.work.Y) :
    (hs ▸ G_fl).out q (cast (congrArg Cold.Shadow.Stage.Y (eqRec_fleet_work hs G_fl).symm) y) = G_fl.out q y := by
  subst hs
  simp

private theorem test_pull_id {K X : Type} [Field K] {A : Env X} (t : Test K A) :
    t.pull A.local_id = t := by
  induction t using Test.induct2 with
  | zero => exact map_zero _
  | tap x h => rw [Test.tap, Test.pull_run]; rfl
  | win w D h => rw [Test.win, Test.pull_run]; rfl
  | add a b ha hb => rw [map_add, ha, hb]

private theorem stage_cast_props {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
    {st₁ st₂ : Cold.Shadow.Stage K A} (hst : st₁ = st₂) :
    ∃ iso : st₁.env.IsIso st₂.env (Equiv.cast (congrArg Cold.Shadow.Stage.Y hst)),
      st₂.aux.pull iso.local = st₁.aux ∧ st₁.base = st₂.base := by
  subst hst
  have hcast_eq : Equiv.cast (congrArg Cold.Shadow.Stage.Y (rfl : st₁ = st₁)) = Equiv.refl st₁.Y := by
    ext x; rfl
  rw [hcast_eq]
  refine ⟨isIso_refl st₁.env, ?_, rfl⟩
  exact (test_pull_congr (isIso_refl st₁.env).local st₁.env.local_id rfl st₁.aux).trans
    (test_pull_id st₁.aux)

private theorem detTapeFleet_generic_eq
    {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S₀ : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S₀ t) (hfin₂ : Finite u.X) (hne₂ : Nonempty u.X)
    (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S₀ (p q l i) = I l i)
    (x₀ : PUnit.{1} → P → u.X → Vec K b) (hx₀ : x₀ = fun q l sym i => u.f (p q l i) sym)
    (ht' : ∀ q l i, u.A.Typed (I l i) (fun y => x₀ q l y i)) :
    let F_empty := (by
      let _ := hfin₂; let _ := hne₂
      exact Fleet.empty u.A x₀ e (fun _ => H₀) weight I d T J :
        Fleet u.A x₀ e (fun _ => H₀) weight I d T J ∅)
    let G_fl := (by
      let _ := hfin₂; let _ := hne₂
      exact F_empty.append F.b PUnit.unit (F.D PUnit.unit) (F.pos PUnit.unit) F.slack
        (ht' PUnit.unit) :
        Fleet u.A x₀ e (fun _ => H₀) weight I d T J (insert PUnit.unit ∅))
    (detTapeFleet u F hs).work = G_fl.work ∧
    ∀ (y : (detTapeFleet u F hs).work.Y)
      (hw : (detTapeFleet u F hs).work = G_fl.work),
      G_fl.out PUnit.unit (cast (congrArg Cold.Shadow.Stage.Y hw) y) =
        (detTapeFleet u F hs).out PUnit.unit y := by
  subst hx₀
  intro F_empty G_fl
  refine ⟨rfl, fun y hw => ?_⟩
  dsimp only [G_fl, Fleet.append, detTapeFleet]
  simp only [ite_true]
  rfl

theorem detTapeFleet_multiLeafInit_work_eq {E : Type} [Field E] [NumberField E]
    [IsGalois ℚ E] {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X_m Z₀ n_kit d_kit G r₄ : ℕ} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Cell X_m) Z₀ n_kit d_kit C_kit ε_kit)
    {e_c H_f : ℝ} {f_sec : Parts X_m Z₀ → Sector} {J : Sector}
    (F₀ : Factory E (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) PUnit.{1} n_kit e_c (fun _ => H_f)
      portion (fun l _ => f_sec l) 0 Finset.univ J)
    (t_top : ℝ) (a₀ b₀ : (Fin G → Fin r₄) → ℕ) (q : Fin G → Fin r₄) :
    let init₀ := multiLeafInitTape r_kit f_sec t_top a₀ b₀
    let F_impl := multiLeafFactory r_kit F₀
    let hs₀ : ∀ (q_u : PUnit.{1}) (l : Parts X_m Z₀) (i : Fin n_kit),
        (fun p : Parts X_m Z₀ × Fin n_kit => f_sec p.1)
          (pairProj (Parts X_m Z₀) n_kit q_u l i) = f_sec l := fun _ _ _ => rfl
    (detTapeFleet (init₀ q) F_impl hs₀).work =
      (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).work := by
  intro init₀ F_impl hs₀
  let _ : Finite (MultiLeafInput r_kit (a₀ q) (b₀ q)) := multiLeafInput_finite r_kit (a₀ q) (b₀ q)
  let _ : Nonempty (MultiLeafInput r_kit (a₀ q) (b₀ q)) := multiLeafInput_nonempty r_kit (a₀ q) (b₀ q)
  let F_empty := Fleet.empty (multiLeafEnv r_kit f_sec (a₀ q) (b₀ q)) (multiLeafRaw r_kit (a₀ q) (b₀ q))
    e_c (fun _ => H_f) portion (fun l _ => f_sec l) 0 Finset.univ J
  let G_fl := F_empty.append F_impl.b PUnit.unit (F_impl.D PUnit.unit) (F_impl.pos PUnit.unit) F_impl.slack
    (multiLeafRaw_typed r_kit f_sec (a₀ q) (b₀ q) PUnit.unit)
  have hU : insert PUnit.unit (∅ : Finset PUnit.{1}) = Finset.univ := by ext x; cases x; simp
  have hml : (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).work = G_fl.work :=
    eqRec_fleet_work hU G_fl
  have hgen := (detTapeFleet_generic_eq (init₀ q)
    (multiLeafInput_finite r_kit (a₀ q) (b₀ q))
    (multiLeafInput_nonempty r_kit (a₀ q) (b₀ q))
    F_impl hs₀ (multiLeafRaw r_kit (a₀ q) (b₀ q)) rfl
    (multiLeafRaw_typed r_kit f_sec (a₀ q) (b₀ q))).1
  exact hgen.trans hml.symm

theorem detTapeFleet_multiLeafInit_out_eq {E : Type} [Field E] [NumberField E]
    [IsGalois ℚ E] {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X_m Z₀ n_kit d_kit G r₄ : ℕ} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Cell X_m) Z₀ n_kit d_kit C_kit ε_kit)
    {e_c H_f : ℝ} {f_sec : Parts X_m Z₀ → Sector} {J : Sector}
    (F₀ : Factory E (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) PUnit.{1} n_kit e_c (fun _ => H_f)
      portion (fun l _ => f_sec l) 0 Finset.univ J)
    (t_top : ℝ) (a₀ b₀ : (Fin G → Fin r₄) → ℕ) (q : Fin G → Fin r₄)
    (y : (detTapeFleet (multiLeafInitTape r_kit f_sec t_top a₀ b₀ q) (multiLeafFactory r_kit F₀)
      (fun q_u l i => (rfl : (fun p : Parts X_m Z₀ × Fin n_kit => f_sec p.1)
        (pairProj (Parts X_m Z₀) n_kit q_u l i) = f_sec l))).work.Y) :
    (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).out PUnit.unit
        (cast (congrArg Cold.Shadow.Stage.Y (detTapeFleet_multiLeafInit_work_eq r_kit F₀ t_top a₀ b₀ q)) y) =
      (detTapeFleet (multiLeafInitTape r_kit f_sec t_top a₀ b₀ q) (multiLeafFactory r_kit F₀)
        (fun q_u l i => (rfl : (fun p : Parts X_m Z₀ × Fin n_kit => f_sec p.1)
          (pairProj (Parts X_m Z₀) n_kit q_u l i) = f_sec l))).out PUnit.unit y := by
  let _ := multiLeafInput_finite r_kit (a₀ q) (b₀ q)
  let _ := multiLeafInput_nonempty r_kit (a₀ q) (b₀ q)
  let init₀ := multiLeafInitTape r_kit f_sec t_top a₀ b₀
  let F_impl := multiLeafFactory r_kit F₀
  let hs₀ : ∀ (q_u : PUnit.{1}) (l : Parts X_m Z₀) (i : Fin n_kit),
      (fun p : Parts X_m Z₀ × Fin n_kit => f_sec p.1)
        (pairProj (Parts X_m Z₀) n_kit q_u l i) = f_sec l := fun _ _ _ => rfl
  let F_empty := Fleet.empty (multiLeafEnv r_kit f_sec (a₀ q) (b₀ q)) (multiLeafRaw r_kit (a₀ q) (b₀ q))
    e_c (fun _ => H_f) portion (fun l _ => f_sec l) 0 Finset.univ J
  let G_fl := F_empty.append F_impl.b PUnit.unit (F_impl.D PUnit.unit) (F_impl.pos PUnit.unit) F_impl.slack
    (multiLeafRaw_typed r_kit f_sec (a₀ q) (b₀ q) PUnit.unit)
  have hU : insert PUnit.unit (∅ : Finset PUnit.{1}) = Finset.univ := by ext x; cases x; simp
  have hgen := detTapeFleet_generic_eq (init₀ q)
    (multiLeafInput_finite r_kit (a₀ q) (b₀ q))
    (multiLeafInput_nonempty r_kit (a₀ q) (b₀ q))
    F_impl hs₀ (multiLeafRaw r_kit (a₀ q) (b₀ q)) rfl
    (multiLeafRaw_typed r_kit f_sec (a₀ q) (b₀ q))
  have h_eq :
      cast (congrArg Cold.Shadow.Stage.Y (detTapeFleet_multiLeafInit_work_eq r_kit F₀ t_top a₀ b₀ q)) y =
        cast (congrArg Cold.Shadow.Stage.Y (eqRec_fleet_work hU G_fl).symm)
          (cast (congrArg Cold.Shadow.Stage.Y hgen.1) y) := by
    rw [cast_cast]
    exact congrArg (fun h => cast h y) (Subsingleton.elim _ _)
  change (hU ▸ G_fl).out PUnit.unit _ = _
  rw [h_eq, eqRec_fleet_out hU G_fl PUnit.unit _]
  exact hgen.2 y hgen.1

private theorem detTapeFleet_tape_congr {K ι P Z : Type} [Field K] [NumberField K]
    [Fintype ι] [Fintype Z] {S₀ : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    {u₁ u₂ : Tape K ι S₀ t} (hu : u₁ = u₂)
    (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S₀ (p q l i) = I l i) :
    (detTapeFleet u₁ F hs).work.env.IsIso (detTapeFleet u₂ F hs).work.env
        (Equiv.cast (congrArg (fun u => (detTapeFleet u F hs).work.Y) hu)) ∧
    ∀ iso : (detTapeFleet u₁ F hs).work.env.IsIso (detTapeFleet u₂ F hs).work.env
        (Equiv.cast (congrArg (fun u => (detTapeFleet u F hs).work.Y) hu)),
      (detTapeFleet u₂ F hs).work.aux.pull iso.local = (detTapeFleet u₁ F hs).work.aux ∧
      (detTapeFleet u₁ F hs).work.base = (detTapeFleet u₂ F hs).work.base ∧
      ∀ y, (detTapeFleet u₂ F hs).out PUnit.unit
          (Equiv.cast (congrArg (fun u => (detTapeFleet u F hs).work.Y) hu) y) =
        (detTapeFleet u₁ F hs).out PUnit.unit y := by
  subst hu
  have hcast_eq : Equiv.cast (congrArg (fun u => (detTapeFleet u F hs).work.Y) (rfl : u₁ = u₁)) =
      Equiv.refl (detTapeFleet u₁ F hs).work.Y := by
    ext x; rfl
  rw [hcast_eq]
  refine ⟨isIso_refl (detTapeFleet u₁ F hs).work.env, fun iso => ⟨?_, rfl, fun y => rfl⟩⟩
  exact (test_pull_congr iso.local (detTapeFleet u₁ F hs).work.env.local_id rfl _).trans
    (test_pull_id _)

set_option maxHeartbeats 2400000 in
def multiLeaf_var_page_grouping {E Λ σ : Type} [Field E] [NumberField E]
    [IsGalois ℚ E] [Profiles]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X_m Z₀ n_kit d_kit G r₄ : ℕ} [NeZero n_kit] [NeZero r₄] {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Cell X_m) Z₀ n_kit d_kit C_kit ε_kit)
    {e_c H_f : ℝ} {f_sec : Parts X_m Z₀ → Sector} {J : Sector}
    (F₀ : Factory E (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) PUnit.{1} n_kit e_c (fun _ => H_f)
      portion (fun l _ => f_sec l) 0 Finset.univ J)
    (t_top : ℝ) (a₀ b₀ : (Fin G → Fin r₄) → ℕ)
    (passes : Fin G → σ → Fin r₄ →
      List (Pass E (Parts X_m Z₀ × Fin n_kit) (pairProj (Parts X_m Z₀) n_kit) t_top))
    (k : Λ → ℕ) (top base0 : ℝ) :
    let init₀ := multiLeafInitTape r_kit f_sec t_top a₀ b₀
    let F_impl := multiLeafFactory r_kit F₀
    let hs₀ : ∀ (q_u : PUnit.{1}) (l : Parts X_m Z₀) (i : Fin n_kit),
        (fun p : Parts X_m Z₀ × Fin n_kit => f_sec p.1)
          (pairProj (Parts X_m Z₀) n_kit q_u l i) = f_sec l := fun _ _ _ => rfl
    Grouping
      (globalPackets init₀ passes (fun _ => F_impl) hs₀ (fun _ => Cut.full J)
        (fun _ => le_rfl) k top J.mass base0 (fun _ => none))
      (packet (fun _ => Cut.full J) (fun _ => le_rfl)
        (multiLeaf_var_page r_kit (fun _ => F₀) a₀ b₀) k top J.mass
        (fun m => base0 + top * Packets.prefixRate E (k m))) := by
  intro init₀ F_impl hs₀
  have _ : ∀ q, Finite (MultiLeafInput r_kit (a₀ q) (b₀ q)) :=
    fun q => multiLeafInput_finite r_kit (a₀ q) (b₀ q)
  have _ : ∀ q, Nonempty (MultiLeafInput r_kit (a₀ q) (b₀ q)) :=
    fun q => multiLeafInput_nonempty r_kit (a₀ q) (b₀ q)
  have ht_eq : ∀ q : Fin G → Fin r₄,
      coordTape init₀ passes (fun _ => none) q = init₀ q :=
    fun q => coordTape_empty init₀ passes q
  let e₁ : ∀ q : Fin G → Fin r₄,
      (detTapeFleet (coordTape init₀ passes (fun _ => none) q) F_impl hs₀).work.Y ≃
        (detTapeFleet (init₀ q) F_impl hs₀).work.Y :=
    fun q => Equiv.cast
      (congrArg (fun u : Tape E (Parts X_m Z₀ × Fin n_kit) (fun p => f_sec p.1) t_top =>
        (detTapeFleet u F_impl hs₀).work.Y) (ht_eq q))
  have hw_eq : ∀ q : Fin G → Fin r₄,
      (detTapeFleet (init₀ q) F_impl hs₀).work =
        (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).work :=
    fun q => detTapeFleet_multiLeafInit_work_eq r_kit F₀ t_top a₀ b₀ q
  let e₂ : ∀ q : Fin G → Fin r₄,
      (detTapeFleet (init₀ q) F_impl hs₀).work.Y ≃
        (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).work.Y :=
    fun q => Equiv.cast (congrArg Cold.Shadow.Stage.Y (hw_eq q))
  let e_coord : ∀ q : Fin G → Fin r₄,
      (detTapeFleet (coordTape init₀ passes (fun _ => none) q) F_impl hs₀).work.Y ≃
        (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).work.Y :=
    fun q => (e₁ q).trans (e₂ q)
  let e_all :
      (globalPackets init₀ passes (fun _ => F_impl) hs₀ (fun _ => Cut.full J)
          (fun _ => le_rfl) k top J.mass base0 (fun _ => none)).Y ≃
        (packet (fun _ => Cut.full J) (fun _ => le_rfl)
          (multiLeaf_var_page r_kit (fun _ => F₀) a₀ b₀) k top J.mass
          (fun m => base0 + top * Packets.prefixRate E (k m))).Y :=
    Equiv.piCongrRight e_coord
  have hc₁ : ∀ q,
      (detTapeFleet (coordTape init₀ passes (fun _ => none) q) F_impl hs₀).work.env.IsIso
        (detTapeFleet (init₀ q) F_impl hs₀).work.env (e₁ q) :=
    fun q => (detTapeFleet_tape_congr (ht_eq q) F_impl hs₀).1
  have hc₂ : ∀ q,
      (detTapeFleet (init₀ q) F_impl hs₀).work.env.IsIso
        (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).work.env (e₂ q) :=
    fun q => (stage_cast_props (hw_eq q)).1
  have hiso_coord : ∀ q,
      (detTapeFleet (coordTape init₀ passes (fun _ => none) q) F_impl hs₀).work.env.IsIso
        (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).work.env (e_coord q) :=
    fun q I x y => ((hc₁ q) I x y).trans ((hc₂ q) I _ _)
  have hiso_all :
      (globalPackets init₀ passes (fun _ => F_impl) hs₀ (fun _ => Cut.full J)
          (fun _ => le_rfl) k top J.mass base0 (fun _ => none)).A.IsIso
        (packet (fun _ => Cut.full J) (fun _ => le_rfl)
          (multiLeaf_var_page r_kit (fun _ => F₀) a₀ b₀) k top J.mass
          (fun m => base0 + top * Packets.prefixRate E (k m))).A e_all :=
    isIso_piCongrRight e_coord hiso_coord
  have hval : ∀ x q u,
      (globalPage init₀ passes (fun _ => F_impl) hs₀ (fun _ => none)).value x q u =
        (multiLeaf_var_page r_kit (fun _ => F₀) a₀ b₀).value (e_all x) q u := by
    intro x q u
    change (detTapeFleet (coordTape init₀ passes (fun _ => none) q) F_impl hs₀).out PUnit.unit (x q) u =
      (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).out PUnit.unit (e₂ q (e₁ q (x q))) u
    have h1 := congrFun (((detTapeFleet_tape_congr (ht_eq q) F_impl hs₀).2 (hc₁ q)).2.2 (x q)) u
    have h2 := congrFun (detTapeFleet_multiLeafInit_out_eq r_kit F₀ t_top a₀ b₀ q (e₁ q (x q))) u
    exact h1.symm.trans h2.symm
  refine {
    e := e_all
    iso := hiso_all
    coords := fun u j x => by
      change datum (Joint.form (globalPage init₀ passes (fun _ => F_impl) hs₀ (fun _ => none)) u) j x =
        datum (Joint.form (multiLeaf_var_page r_kit (fun _ => F₀) a₀ b₀) u) j (e_all x)
      rw [Joint.single (globalPage init₀ passes (fun _ => F_impl) hs₀ (fun _ => none)) u j x]
      rw [Joint.single (multiLeaf_var_page r_kit (fun _ => F₀) a₀ b₀) u j (e_all x)]
      exact hval x j u
    prior := fun l => by
      let U₁ := globalPage init₀ passes (fun _ => F_impl) hs₀ (fun _ => none)
      let U₂ := multiLeaf_var_page r_kit (fun _ => F₀) a₀ b₀
      let hiso_loc :
          (Env.pi fun q =>
              (detTapeFleet (coordTape init₀ passes (fun _ => none) q) F_impl hs₀).work.env).Local
            (Env.pi fun q => (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).work.env) e_all :=
        hiso_all.local
      change U₁.marker + outputs (modrow (fun _ => Cut.full J) (fun _ => le_rfl) (k l) top) U₁.typed =
        (U₂.marker + outputs (modrow (fun _ => Cut.full J) (fun _ => le_rfl) (k l) top) U₂.typed).pull
          hiso_loc
      erw [map_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · have hzero : ∀ q, (coordTape init₀ passes (fun _ => none) q).marks = 0 := by
          intro q
          rw [coordTape_empty]
          change ∑ i : Empty, _ = 0
          simp
        have hm0 : (testPi fun q => (coordTape init₀ passes (fun _ => none) q).marks).pull
            (globalFleet init₀ passes (fun _ => F_impl) hs₀ (fun _ => none)).work.loc = 0 := by
          simp [testPi, hzero]
        have hU₁m : U₁.marker =
            testPi (fun q => (detTapeFleet (coordTape init₀ passes (fun _ => none) q) F_impl hs₀).work.aux) := by
          change (testPi fun q => (coordTape init₀ passes (fun _ => none) q).marks).pull
              (globalFleet init₀ passes (fun _ => F_impl) hs₀ (fun _ => none)).work.loc +
              testPi (fun q => (detTapeFleet (coordTape init₀ passes (fun _ => none) q) F_impl hs₀).work.aux) = _
          rw [hm0, zero_add]
        have hU₂m : U₂.marker =
            testPi (fun q => (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).work.aux) := by
          dsimp only [U₂, multiLeaf_var_page, reindexPage, pagePi, multiLeaf_startPage, page]
          simp_rw [map_zero, zero_add]
          rfl
        rw [hU₁m, hU₂m]
        dsimp only [U₁, U₂, globalPage, page, multiLeaf_var_page, reindexPage, pagePi, multiLeaf_startPage]
        unfold testPi
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp only
        have hp₁ := ((detTapeFleet_tape_congr (ht_eq q) F_impl hs₀).2 (hc₁ q)).1
        have hp₂ := (stage_cast_props (hw_eq q)).2.1
        refine (congrArg (WindowPrice.Test.pull _) hp₁.symm).trans ?_
        refine (congrArg (fun z => (WindowPrice.Test.pull _ z).pull _) hp₂.symm).trans ?_
        refine (congrArg (WindowPrice.Test.pull _) (test_pull_pull (hc₂ q).local (hc₁ q).local _)).trans ?_
        refine (congrArg (WindowPrice.Test.pull _)
          (test_pull_congr ((hc₂ q).local.comp (hc₁ q).local) (hiso_coord q).local rfl _)).trans ?_
        refine (test_pull_pull (hiso_coord q).local _ _).trans ?_
        refine (test_pull_congr ((hiso_coord q).local.comp (localPi _ q))
          ((localPi _ q).comp hiso_loc) rfl _).trans ?_
        exact (test_pull_pull (localPi _ q) hiso_loc _).symm
      · have hpull : ∀ {X Y : Type} {A : Cone.Env X} {E' : Cone.Env Y} {g' : Y → X} (hg' : E'.Local A g')
            (tp : Tap E A) (t : ℝ),
            (WindowPrice.Test.pull hg') (WindowPrice.Test.tap tp t) = WindowPrice.Test.tap (tp.pull hg') t :=
          fun _ _ _ => rfl
        dsimp only [U₁, U₂, globalPage, page, multiLeaf_var_page, reindexPage, pagePi, multiLeaf_startPage]
        unfold Prior.outputs
        rw [map_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        erw [hpull]
        exact congrArg (fun z => WindowPrice.Test.tap z _) (Tap.ext rfl (funext fun x => hval x u.2 u.1) rfl)
    cut := rfl
    mass := rfl
    price := by
      ext l
      let U₁ := globalPage init₀ passes (fun _ => F_impl) hs₀ (fun _ => none)
      let U₂ := multiLeaf_var_page r_kit (fun _ => F₀) a₀ b₀
      change U₁.base / Joint.scale G r₄ n_kit J.mass + (base0 + top * Packets.prefixRate E (k l)) =
        U₂.base / Joint.scale G r₄ n_kit J.mass + (base0 + top * Packets.prefixRate E (k l))
      congr 2
      have hcap0 : ∀ q, Alphabet.capacity (fun p : Parts X_m Z₀ × Fin n_kit => f_sec p.1)
          (coordTape init₀ passes (fun _ => none) q).key
          (coordTape init₀ passes (fun _ => none) q).bands
          (coordTape init₀ passes (fun _ => none) q).top = 0 := by
        intro q
        rw [coordTape_empty]
        change ∑ _ : Empty, _ = 0
        simp
      change (∑ q, (detTapeFleet (coordTape init₀ passes (fun _ => none) q) F_impl hs₀).work.base) +
          (∑ q, Alphabet.capacity _ _ _ _) =
        ∑ q, ((multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).work.base + 0)
      simp only [hcap0, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr rfl fun q _ =>
        ((detTapeFleet_tape_congr (ht_eq q) F_impl hs₀).2 (hc₁ q)).2.1.trans
          (stage_cast_props (hw_eq q)).2.2
  }

set_option maxHeartbeats 1600000 in
theorem globalPackets_empty_lowerStart
    {E Λ σ : Type} [Field E] [NumberField E]
    [IsGalois ℚ E] [Profiles] [Bose] [Degree.SegreTheory]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X_m Z₀ n_kit d_kit G r₄ : ℕ} [NeZero n_kit] [NeZero r₄] {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Cell X_m) Z₀ n_kit d_kit C_kit ε_kit)
    {e_c H_f : ℝ} {f_sec : Parts X_m Z₀ → Sector} {J : Sector}
    (F₀ : Factory E (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) PUnit.{1} n_kit e_c (fun _ => H_f)
      portion (fun l _ => f_sec l) 0 Finset.univ J)
    (hf_mass : ∀ l, (f_sec l).mass = J.mass)
    (t_top : ℝ) (a₀ b₀ : (Fin G → Fin r₄) → ℕ)
    (ha₀ : ∀ q, 0 < a₀ q) (hb₀ : ∀ q, 0 < b₀ q)
    (passes : Fin G → σ → Fin r₄ →
      List (Pass E (Parts X_m Z₀ × Fin n_kit) (pairProj (Parts X_m Z₀) n_kit) t_top))
    (W : WindowPrice.System E)
    {α β : Type} (C : Menu E α β σ G r₄) (k : Λ → ℕ) (top base0 ζ : ℝ)
    (s_open ε_aux : (Fin G → Fin r₄) → ℝ)
    (hJ : 0 < J.mass) (hs_nn : ∀ q, 0 ≤ s_open q) (htop : 0 ≤ top)
    (he0 : 0 ≤ e_c) (hε_aux : ∀ q, 0 < ε_aux q)
    (hs : ∀ q (i : Pool.Places T_kit),
      2 * (top + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e_c * (s_open q / 2)) *
        (poolKit_fullExtent r_kit (a₀ q) (b₀ q) i : ℝ) ≤ s_open q)
    (hHf : ∀ q, s_open q + top +
      (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e_c * (s_open q / 2) + s_open q / 2 ≤ H_f)
    (l : Λ) [NeZero (k l)]
    (hm_div : ∀ q (j : Fin n_kit), k l ∣ varUMod r_kit a₀ b₀ q j)
    (hmarg :
      let δ : (Fin G → Fin r₄) → ℝ := fun q =>
        4 * (∑ i : Pool.Places T_kit, cirFallSum r_kit (a₀ q) (b₀ q) i top (F₀.D PUnit.unit)) +
        3 * (J.mass * ((circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e_c * (s_open q / 2)) *
          r_kit.ctx.logSize (poolKit_fullExtent r_kit (a₀ q) (b₀ q))) +
        6 * (multiLeafFleet r_kit F₀ (a₀ q) (b₀ q)).work.err + ε_aux q;
      Joint.scale G r₄ n_kit J.mass * (base0 + (top / 2) * C.slope 1 - ζ) + (∑ q, δ q) ≤
        J.mass * (top / 2) *
          (∑ q : Fin G → Fin r₄, r_kit.ctx.logSize (poolKit_fullExtent r_kit (a₀ q) (b₀ q)))) :
    let init₀ := multiLeafInitTape r_kit f_sec t_top a₀ b₀;
    let F_impl := multiLeafFactory r_kit F₀;
    let hs₀ : ∀ (q_u : PUnit.{1}) (l : Parts X_m Z₀) (i : Fin n_kit),
        (fun p : Parts X_m Z₀ × Fin n_kit => f_sec p.1)
          (pairProj (Parts X_m Z₀) n_kit q_u l i) = f_sec l := fun _ _ _ => rfl;
    -ζ ≤ Packets.error W
      (globalPackets init₀ passes (fun _ => F_impl) hs₀ (fun _ => Cut.full J)
        (fun _ => le_rfl) k top J.mass base0 (fun _ => none))
      l (C.slope (k l)) (top / 2) := by
  intro init₀ F_impl hs₀
  let G_iso := multiLeaf_var_page_grouping r_kit F₀ t_top a₀ b₀ passes k top base0
  have hcost :
      Packets.error W
        (globalPackets init₀ passes (fun _ => F_impl) hs₀ (fun _ => Cut.full J)
          (fun _ => le_rfl) k top J.mass base0 (fun _ => none))
        l (C.slope (k l)) (top / 2) =
      Packets.error W
        (packet (fun _ => Cut.full J) (fun _ => le_rfl)
          (multiLeaf_var_page r_kit (fun _ => F₀) a₀ b₀) k top J.mass
          (fun m => base0 + top * Packets.prefixRate E (k m)))
        l (C.slope (k l)) (top / 2) := by
    rw [Packets.error_eq, Packets.error_eq, G_iso.cost]
  rw [hcost]
  exact multiLeaf_var_lowerStart r_kit (fun _ => F₀) (fun _ => hf_mass) ha₀ hb₀ W C k top base0 ζ
    s_open ε_aux hJ hs_nn htop he0 hε_aux hs hHf l hm_div hmarg

end LowerStartAlignment

/-! ## Section 4: Factory Quote, Step Cost, Paid Leaves Endpoints, and `lowerFleet` Step Selectors -/

section OutputQuoteStepCostAndEndpoints

open Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output

section FactoryQuoteAndTapeSize

theorem multiLeaf_implant_bounds {E J₀ : Type} [Field E] [NumberField E] [Fintype J₀]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {Z₀ n_kit d_kit : ℕ} [NeZero n_kit] {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit J₀ Z₀ n_kit d_kit C_kit ε_kit) (hC_nn : 0 ≤ C_kit) :
    let b_std := RingOfIntegers.basis E
    let C_b := (exists_basis_arch_const b_std).choose
    let B_arch := basisSumSup E
    let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
    let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
    let M_init := W_mat + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1)
    let M_inc := Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
      2 * (W_δ + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1))
    (∀ l, Shadow.initial b_std (Carry.rows (r_kit.matrix l)) ≤ M_init) ∧
    Shadow.increment b_std (Polynomial.residue n_kit r_kit.ctx.δ) ≤ M_inc := by
  intro b_std C_b B_arch W_mat W_δ M_init M_inc
  have hCb_ge : 1 ≤ C_b := (exists_basis_arch_const b_std).choose_spec.1
  have hmult_nn : 0 ≤ Shadow.multCost b_std := multCost_nonneg' b_std
  have hWmat_nn : 0 ≤ W_mat := Real.log_nonneg (le_max_left _ _)
  have hWδ_nn : 0 ≤ W_δ := Real.log_nonneg (le_max_left _ _)
  have hlogn_nn : 0 ≤ Real.log ((n_kit : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n_kit by positivity])
  have hlogn2_nn : 0 ≤ Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n_kit * n_kit : ℕ) by positivity])
  have hMinit_nn : 0 ≤ M_init := by dsimp only [M_init]; linarith
  have hmat_bound : ∀ l (i j : Fin n_kit) (τ : E →+* ℂ),
      ‖τ (Carry.rows (r_kit.matrix l) i j : E)‖ ≤ 1 + (v_kit.resPrime.val : ℝ) * C_kit := by
    intro l i j τ
    dsimp only [Carry.rows, Pool.Kit.matrix, Carry.Shear.lin, LinearMap.coe_mk, AddHom.coe_mk,
      Carry.Shear.apply, Carry.Shear.project]
    have hlin := (r_kit.top l).lin_bound
    have hPi_norm : ∀ k : Fin n_kit,
        ‖τ (((Pi.single (M := fun _ : Fin n_kit => 𝓞 E) j 1 k) : 𝓞 E) : E)‖ ≤ 1 := fun k => by
      by_cases hk : k = j
      · subst hk; simp only [Pi.single_eq_same, map_one, norm_one, le_rfl]
      · simp only [Pi.single_eq_of_ne hk, map_zero, norm_zero, zero_le_one]
    split_ifs with hi
    · simp only [map_add, map_sum]
      refine (norm_add_le _ _).trans (add_le_add (hPi_norm _) ?_)
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k : Fin n_kit,
          ‖τ ((if Pool.count l * d_kit ≤ k.val then
              (r_kit.top l).U ⟨i.val, hi⟩ k * Pi.single (M := fun _ : Fin n_kit => 𝓞 E) j 1 k
              else 0 : 𝓞 E) : E)‖ ≤
            if k = j then (v_kit.resPrime.val : ℝ) * C_kit else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte]
          split_ifs
          · rw [Pi.single_eq_same, mul_one]
            exact hlin ⟨i.val, hi⟩ k τ
          · simp [mul_nonneg (Nat.cast_nonneg _) hC_nn]
        · have h0 : (if Pool.count l * d_kit ≤ k.val then
              (r_kit.top l).U ⟨i.val, hi⟩ k * Pi.single (M := fun _ : Fin n_kit => 𝓞 E) j 1 k
              else 0 : 𝓞 E) = 0 := by
            simp [Pi.single_eq_of_ne hkj]
          simp only [h0, hkj, ↓reduceIte, map_zero, norm_zero, le_refl]
      refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
      simp [Finset.sum_ite_eq']
    · exact (hPi_norm i).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hC_nn))
  have hBarch_nn : 0 ≤ B_arch :=
    Finset.sum_nonneg fun τ _ => basisSum_nonneg E τ
  have hδ_arch : ∀ (τ : E →+* ℂ), ‖τ (r_kit.ctx.δ : E)‖ ≤
      B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2 := by
    intro τ
    have hsum : r_kit.ctx.δ = ∑ i, (b_std.equivFun r_kit.ctx.δ i : ℤ) • b_std i :=
      Shadow.reconstruct b_std r_kit.ctx.δ
    have hxK : (r_kit.ctx.δ : E) =
        ∑ i, ((b_std.equivFun r_kit.ctx.δ i : ℤ) : E) * ((b_std i : 𝓞 E) : E) := by
      conv_lhs => rw [hsum]
      simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast]
    have hshort := r_kit.short
    have hnorm1 : ‖τ (r_kit.ctx.δ : E)‖ ≤
        basisSum E τ * Real.exp (Real.log ((v_kit.resPrime.val * Carry.support T_kit) ^ 2 : ℕ)) := by
      rw [hxK, map_sum]
      refine (norm_sum_le _ _).trans ?_
      rw [basisSum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, mul_comm]
      exact mul_le_mul_of_nonneg_left (hshort i) (norm_nonneg _)
    have hexp_pos : (0 : ℕ) < (v_kit.resPrime.val * Carry.support T_kit) ^ 2 :=
      pow_pos (Nat.mul_pos v_kit.resPrime.property.pos (Carry.support_pos T_kit)) 2
    have hexp_eq : Real.exp (Real.log (((v_kit.resPrime.val * Carry.support T_kit) ^ 2 : ℕ) : ℝ)) =
        ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2 := by
      rw [Real.exp_log (by exact_mod_cast hexp_pos)]
      push_cast
      rfl
    rw [hexp_eq] at hnorm1
    exact hnorm1.trans (mul_le_mul_of_nonneg_right (basisSum_le_basisSumSup τ) (by positivity))
  have hM_mat_nn : 0 ≤ 1 + (v_kit.resPrime.val : ℝ) * C_kit :=
    add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hC_nn)
  have hinit_le : ∀ l (i : Fin n_kit),
      Shadow.coeffCost b_std (Carry.rows (r_kit.matrix l) i) ≤ M_init := fun l i => by
    rw [Shadow.coeffCost]
    have hrad := radius_le_of_norm b_std (fun (_ : PUnit) => Carry.rows (r_kit.matrix l) i)
      hM_mat_nn (fun _ j τ => hmat_bound l i j τ)
    have hexp := expandCost_fin_le n_kit
    dsimp only [M_init, W_mat]
    linarith
  have hinit_worst : ∀ l, Shadow.initial b_std (Carry.rows (r_kit.matrix l)) ≤ M_init := fun l => by
    rw [Shadow.initial]
    exact worst_le_of_nonneg _ hMinit_nn fun i => hinit_le l i
  have hM_δ_nn : 0 ≤ max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2) :=
    le_trans zero_le_one (le_max_left _ _)
  have hres_inc : Shadow.increment b_std (Polynomial.residue n_kit r_kit.ctx.δ) ≤ M_inc := by
    rw [Shadow.increment]
    have hexp1 : Shadow.expandCost (Fin (Polynomial.residue n_kit r_kit.ctx.δ).m) ≤
        Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) := by
      dsimp only [Polynomial.residue, Shadow.expandCost]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      exact le_rfl
    have hfst : ∀ (i : Fin n_kit) (u : Fin (n_kit * n_kit)),
        Shadow.coeffCost b_std ((Polynomial.residue n_kit r_kit.ctx.δ).fst i u) ≤
          W_δ + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1) := by
      intro i u
      rw [Shadow.coeffCost]
      have hnorm : ∀ (_ : PUnit) (j : Fin n_kit) (τ : E →+* ℂ),
          ‖τ (((Polynomial.residue n_kit r_kit.ctx.δ).fst i u j : 𝓞 E) : E)‖ ≤
            max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2) := by
        intro _ j τ
        dsimp only [Polynomial.residue, Polynomial.pick]
        by_cases hj : j = (Polynomial.spread n_kit u).1
        · subst hj
          rw [Pi.single_eq_same]
          split_ifs
          · have hlt : ((Polynomial.spread n_kit u).1.val + (Polynomial.spread n_kit u).2.val) < 2 * n_kit := by
              have h1 := (Polynomial.spread n_kit u).1.isLt
              have h2 := (Polynomial.spread n_kit u).2.isLt
              omega
            have hdiv : ((Polynomial.spread n_kit u).1.val + (Polynomial.spread n_kit u).2.val) / n_kit < 2 :=
              Nat.div_lt_iff_lt_mul (NeZero.pos n_kit) |>.mpr hlt
            cases hq_div : ((Polynomial.spread n_kit u).1.val + (Polynomial.spread n_kit u).2.val) / n_kit with
            | zero =>
              rw [pow_zero]
              simp only [map_one, norm_one]
              exact le_max_left _ _
            | succ k_div =>
              have hk_eq : k_div = 0 := by rw [hq_div] at hdiv; omega
              subst hk_eq
              rw [pow_one]
              exact (hδ_arch τ).trans (le_max_right _ _)
          · simp only [map_zero, norm_zero]; exact hM_δ_nn
        · rw [Pi.single_eq_of_ne hj]
          simp only [map_zero, norm_zero]; exact hM_δ_nn
      have hrad := radius_le_of_norm b_std (fun (_ : PUnit) => (Polynomial.residue n_kit r_kit.ctx.δ).fst i u)
        hM_δ_nn hnorm
      have hexp := expandCost_fin_le n_kit
      dsimp only [W_δ]
      linarith
    have hsnd : ∀ (i : Fin n_kit) (u : Fin (n_kit * n_kit)),
        Shadow.coeffCost b_std ((Polynomial.residue n_kit r_kit.ctx.δ).snd i u) ≤
          W_δ + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1) := by
      intro i u
      rw [Shadow.coeffCost]
      have hnorm : ∀ (_ : PUnit) (j : Fin n_kit) (τ : E →+* ℂ),
          ‖τ (((Polynomial.residue n_kit r_kit.ctx.δ).snd i u j : 𝓞 E) : E)‖ ≤
            max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2) := by
        intro _ j τ
        dsimp only [Polynomial.residue, Polynomial.pick]
        by_cases hj : j = (Polynomial.spread n_kit u).2
        · subst hj
          rw [Pi.single_eq_same]
          simp only [map_one, norm_one]
          exact le_max_left _ _
        · rw [Pi.single_eq_of_ne hj]
          simp only [map_zero, norm_zero]; exact hM_δ_nn
      have hrad := radius_le_of_norm b_std (fun (_ : PUnit) => (Polynomial.residue n_kit r_kit.ctx.δ).snd i u)
        hM_δ_nn hnorm
      have hexp := expandCost_fin_le n_kit
      dsimp only [W_δ]
      linarith
    have hworst := worst_le_of_nonneg
      (fun t : Fin n_kit × Fin (Polynomial.residue n_kit r_kit.ctx.δ).m =>
        Shadow.coeffCost b_std ((Polynomial.residue n_kit r_kit.ctx.δ).fst t.1 t.2) +
          Shadow.coeffCost b_std ((Polynomial.residue n_kit r_kit.ctx.δ).snd t.1 t.2))
      (by linarith) (fun t => add_le_add (hfst t.1 t.2) (hsnd t.1 t.2))
    dsimp only [M_inc]
    linarith
  exact ⟨hinit_worst, hres_inc⟩

theorem multiLeafFactory_gateCount_le {E : Type} [Field E] [NumberField E]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X Z₀ d₀ n_kit d_kit : ℕ} [NeZero n_kit] {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X) Z₀ n_kit d_kit C_kit ε_kit)
    (hz : Z₀ + 1 = 2 ^ d₀) (η H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Erdos137.Relative.Cell X) Z₀ d₀)) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f)
    (q : PUnit.{1}) :
    let F₀ := constFactory E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
    gateCount ((multiLeafFactory r_kit F₀).D q) ≤ Fintype.card (Parts X Z₀) := by
  cases q
  change gateCount (implant r_kit.matrix r_kit.ctx.δ _) ≤ _
  rw [gateCount_implant]
  exact constFactory_gateCount_le E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ

theorem multiLeafFactory_width_le {E : Type} [Field E] [NumberField E]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X Z₀ d₀ n_kit d_kit : ℕ} [NeZero n_kit] {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X) Z₀ n_kit d_kit C_kit ε_kit)
    (hC_nn : 0 ≤ C_kit)
    (hz : Z₀ + 1 = 2 ^ d₀) (η H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Erdos137.Relative.Cell X) Z₀ d₀)) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f)
    (W : ℝ) (q : PUnit.{1}) :
    let F₀ := constFactory E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
    let F_impl := multiLeafFactory r_kit F₀
    let b_std := RingOfIntegers.basis E
    let C_b := (exists_basis_arch_const b_std).choose
    let B_arch := basisSumSup E
    let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
    let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
    let M_init := W_mat + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1)
    let M_inc := Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
      2 * (W_δ + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1))
    (F_impl.D q).width F_impl.b (fun _ => W) F_impl.ℓ ≤
      (Fintype.card (Parts X Z₀) : ℝ) * (W + M_init + M_inc + 3 * ℓ_f) := by
  intro F₀ F_impl b_std C_b B_arch W_mat W_δ M_init M_inc
  cases q
  obtain ⟨hinit_worst, hres_inc⟩ := multiLeaf_implant_bounds r_kit hC_nn
  change (implant r_kit.matrix r_kit.ctx.δ (F₀.D PUnit.unit)).width b_std (fun _ => W) ℓ_f ≤ _
  have hcw := circuitWidth_implant_le b_std (fun _ => W) ℓ_f M_init M_inc
    r_kit.matrix r_kit.ctx.δ hinit_worst hres_inc (F₀.D PUnit.unit)
  have hgc : (gateCount (F₀.D PUnit.unit) : ℝ) ≤ Fintype.card (Parts X Z₀) := by
    exact_mod_cast constFactory_gateCount_le E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
  have hWδ_nn : 0 ≤ W_δ := Real.log_nonneg (le_max_left _ _)
  have hmult_nn : 0 ≤ Shadow.multCost b_std := multCost_nonneg' b_std
  have hlogn_nn : 0 ≤ Real.log ((n_kit : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n_kit by positivity])
  have hlogn2_nn : 0 ≤ Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n_kit * n_kit : ℕ) by positivity])
  have hinc_nn : 0 ≤ M_inc + 3 * ℓ_f := by dsimp only [M_inc]; positivity
  refine hcw.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (Fintype.card (Parts X Z₀) : ℝ) * W + (Fintype.card (Parts X Z₀) : ℝ) * M_init +
        (gateCount (F₀.D PUnit.unit) : ℝ) * (M_inc + 3 * ℓ_f)
      ≤ (Fintype.card (Parts X Z₀) : ℝ) * W + (Fintype.card (Parts X Z₀) : ℝ) * M_init +
        (Fintype.card (Parts X Z₀) : ℝ) * (M_inc + 3 * ℓ_f) := by gcongr
    _ = (Fintype.card (Parts X Z₀) : ℝ) * (W + M_init + M_inc + 3 * ℓ_f) := by ring

theorem output_circuit_multiLeafFactory_le {E : Type} [Field E] [NumberField E]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X Z₀ d₀ n_kit d_kit : ℕ} [NeZero n_kit] {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X) Z₀ n_kit d_kit C_kit ε_kit)
    (hC_nn : 0 ≤ C_kit)
    (hz : Z₀ + 1 = 2 ^ d₀) (η H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Erdos137.Relative.Cell X) Z₀ d₀)) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f)
    (W : ℝ) (hW : 0 ≤ W) :
    let F₀ := constFactory E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
    let F_impl := multiLeafFactory r_kit F₀
    let b_std := RingOfIntegers.basis E
    let C_b := (exists_basis_arch_const b_std).choose
    let B_arch := basisSumSup E
    let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
    let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
    let M_init := W_mat + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1)
    let M_inc := Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
      2 * (W_δ + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1))
    let W_q := (Fintype.card (Parts X Z₀) : ℝ) * (W + M_init + M_inc + 3 * ℓ_f)
    circuitFee F_impl W ≤
      (n_kit : ℝ) * ((Fintype.card (Parts X Z₀) : ℝ) *
        levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
        (2 * W_q + 48) * Real.exp (-ℓ_f / 4)) := by
  intro F₀ F_impl b_std C_b B_arch W_mat W_δ M_init M_inc W_q
  have hcb := circuit_bound F_impl W
  have hlt_eq : levelTop H_f (0 + (Finset.univ : Finset (Parts X Z₀)).card) =
      levelTop H_f (Fintype.card (Parts X Z₀)) := by
    rw [zero_add, Finset.card_univ]
  have hcomp : complexity F_impl W ≤
      (Fintype.card (Parts X Z₀) : ℝ) * levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) * (2 * W_q + 48) := by
    unfold complexity
    have hWmat_nn : 0 ≤ W_mat := Real.log_nonneg (le_max_left _ _)
    have hWδ_nn : 0 ≤ W_δ := Real.log_nonneg (le_max_left _ _)
    have hmult_nn : 0 ≤ Shadow.multCost b_std := multCost_nonneg' b_std
    have hlogn_nn : 0 ≤ Real.log ((n_kit : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n_kit by positivity])
    have hlogn2_nn : 0 ≤ Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n_kit * n_kit : ℕ) by positivity])
    have hWq_nn : 0 ≤ W_q := by dsimp only [W_q, M_init, M_inc]; positivity
    have hlt_nn : 0 ≤ levelTop H_f (Fintype.card (Parts X Z₀)) := by unfold levelTop; positivity
    have hnn : 0 ≤ (Fintype.card (Parts X Z₀) : ℝ) * levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) * (2 * W_q + 48) := by positivity
    refine worst_le_of_nonneg _ hnn fun q => ?_
    have hgc : (gateCount (F_impl.D q) : ℝ) ≤ Fintype.card (Parts X Z₀) := by
      exact_mod_cast multiLeafFactory_gateCount_le r_kit hz η H_f ℓ_f hN hH hℓ q
    have hw_le := multiLeafFactory_width_le r_kit hC_nn hz η H_f ℓ_f hN hH hℓ W q
    have hw_nn : 0 ≤ (F_impl.D q).width F_impl.b (fun _ => W) F_impl.ℓ :=
      circuitWidth_nonneg F_impl.b _ F_impl.ℓ (fun _ => hW) F_impl.slack _
    change (gateCount (F_impl.D q) : ℝ) *
        levelTop H_f (0 + (Finset.univ : Finset (Parts X Z₀)).card) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
        (2 * (F_impl.D q).width F_impl.b (fun _ => W) F_impl.ℓ + 48) ≤ _
    rw [hlt_eq]
    gcongr
  have hℓ_eq : F_impl.ℓ = ℓ_f := rfl
  have hcard1 : (Fintype.card PUnit.{1} : ℝ) = 1 := by simp
  refine hcb.trans ?_
  rw [hcard1, mul_one, hℓ_eq]
  gcongr

theorem output_quote_multiLeafFactory_le {E : Type} [Field E] [NumberField E]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X Z₀ d₀ n_kit d_kit : ℕ} [NeZero n_kit] {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X) Z₀ n_kit d_kit C_kit ε_kit)
    (hC_nn : 0 ≤ C_kit)
    (hz : Z₀ + 1 = 2 ^ d₀) (η H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Erdos137.Relative.Cell X) Z₀ d₀)) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f)
    (B W L t δ : ℝ) (k_len : ℕ) (hW : 0 ≤ W) (_hL : 0 ≤ L) (_ht : 0 ≤ t) (_hδ : 0 ≤ δ) :
    let F₀ := constFactory E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
    let F_impl := multiLeafFactory r_kit F₀
    let ω := (partsJ X Z₀ d₀ η hz hN).mass
    let b_std := RingOfIntegers.basis E
    let C_b := (exists_basis_arch_const b_std).choose
    let B_arch := basisSumSup E
    let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
    let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
    let M_init := W_mat + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1)
    let M_inc := Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
      2 * (W_δ + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1))
    let W_q := (Fintype.card (Parts X Z₀) : ℝ) * (W + M_init + M_inc + 3 * ℓ_f)
    quote F_impl B W L ω t δ k_len ≤
      (k_len : ℝ) * ((Fintype.card (Parts X Z₀) : ℝ) *
        levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
        (2 * W_q + 48) * Real.exp (-ℓ_f / 4) / ω +
        δ * L * multiplier F_impl B W) + L * (3 * δ * t) := by
  intro F₀ F_impl ω b_std C_b B_arch W_mat W_δ M_init M_inc W_q
  unfold quote
  have hWmat_nn : 0 ≤ W_mat := Real.log_nonneg (le_max_left _ _)
  have hWδ_nn : 0 ≤ W_δ := Real.log_nonneg (le_max_left _ _)
  have hmult_nn : 0 ≤ Shadow.multCost b_std := multCost_nonneg' b_std
  have hlogn_nn : 0 ≤ Real.log ((n_kit : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n_kit by positivity])
  have hlogn2_nn : 0 ≤ Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n_kit * n_kit : ℕ) by positivity])
  have hWq_nn : 0 ≤ W_q := by dsimp only [W_q, M_init, M_inc]; positivity
  have hlt_nn : 0 ≤ levelTop H_f (Fintype.card (Parts X Z₀)) := by unfold levelTop; positivity
  have hlt_eq : levelTop H_f (0 + (Finset.univ : Finset (Parts X Z₀)).card) =
      levelTop H_f (Fintype.card (Parts X Z₀)) := by
    rw [zero_add, Finset.card_univ]
  have hcomp : complexity F_impl W ≤
      (Fintype.card (Parts X Z₀) : ℝ) * levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) * (2 * W_q + 48) := by
    unfold complexity
    have hnn : 0 ≤ (Fintype.card (Parts X Z₀) : ℝ) * levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) * (2 * W_q + 48) := by positivity
    refine worst_le_of_nonneg _ hnn fun q => ?_
    have hgc : (gateCount (F_impl.D q) : ℝ) ≤ Fintype.card (Parts X Z₀) := by
      exact_mod_cast multiLeafFactory_gateCount_le r_kit hz η H_f ℓ_f hN hH hℓ q
    have hw_le := multiLeafFactory_width_le r_kit hC_nn hz η H_f ℓ_f hN hH hℓ W q
    have hw_nn : 0 ≤ (F_impl.D q).width F_impl.b (fun _ => W) F_impl.ℓ :=
      circuitWidth_nonneg F_impl.b _ F_impl.ℓ (fun _ => hW) F_impl.slack _
    change (gateCount (F_impl.D q) : ℝ) *
        levelTop H_f (0 + (Finset.univ : Finset (Parts X Z₀)).card) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
        (2 * (F_impl.D q).width F_impl.b (fun _ => W) F_impl.ℓ + 48) ≤ _
    rw [hlt_eq]
    gcongr
  have hω_pos : 0 < ω := by
    dsimp only [ω]
    rw [partsJ_mass]
    have := hN.pos
    positivity
  have hℓ_eq : F_impl.ℓ = ℓ_f := rfl
  rw [hℓ_eq]
  gcongr

end FactoryQuoteAndTapeSize

section JointStepAndEndpoints

variable {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym]
  [IsGalois ℚ E] {X Z₀ M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
  {V U : J_sym → Actual E} {fee : J_sym → ℝ}
  {D_leaf : ∀ i, LeafData hζ t_mesh X Z₀ (V i) (fee i)}
  {A : Arrangement hζ V U fee D_leaf} {n_coord G m₁ n_kit : ℕ}
  {C_alloc C₀ : ℝ} {D_alloc : ℕ} {T_supp : Finset (FinPlace E)}
  {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}

theorem GridAllocBase.jointFactor_log_le [Nonempty (Parts X Z₀)]
    {R_p : ℝ} (hRp : Real.log ((B.p (some (Fin.last _))).val : ℝ) ≤ R_p)
    (y : Parts X Z₀) (s : Fin (Fintype.card J_sym + 1)) :
    Real.log |(B.jointFactor y s : ℝ)| ≤ R_p + meshMaxVol A := by
  have hd_pos : (0 : ℝ) < Module.finrank ℚ E :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := E))
  have hcard_gal : (Fintype.card (Gal(E/ℚ)) : ℝ) = Module.finrank ℚ E := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hstep1 :
      (∑ g' : Gal(E/ℚ), (Module.finrank ℚ E : ℝ) * ∑ j : Fin (Fintype.card J_sym),
        if s.val ≤ j.val then ∑ i : Fin ((B.a_yg y g').n j),
          Real.log (((B.a_yg y g').p j i).val : ℝ) else 0) ≤
      ∑ g' : Gal(E/ℚ), ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) -
        (ordinary B.p s - symVol A y g' s)) := by
    refine Finset.sum_le_sum fun g' _ => ?_
    rw [Finset.mul_sum]
    calc (∑ j : Fin (Fintype.card J_sym), (Module.finrank ℚ E : ℝ) *
          if s.val ≤ j.val then ∑ i : Fin ((B.a_yg y g').n j),
            Real.log (((B.a_yg y g').p j i).val : ℝ) else 0)
        = ∑ j : Fin (Fintype.card J_sym), if s.val ≤ j.val then
            (Module.finrank ℚ E : ℝ) * ∑ i : Fin ((B.a_yg y g').n j),
              Real.log (((B.a_yg y g').p j i).val : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ ≤ ∑ j : Fin (Fintype.card J_sym), if s.val ≤ j.val then
            (Module.finrank ℚ E : ℝ) * ∑ i : Fin ((B.a_yg y g').n j), (B.a_yg y g').w j i else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · exact mul_le_mul_of_nonneg_left (sum_log_p_le_w y g' j) hd_pos.le
          · exact le_rfl
      _ = ∑ j : Fin (Fintype.card J_sym), if s.val ≤ j.val then
            PrimeSplit.increment (ordinary B.p) (symVol A y g') j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · exact allocation_sum_w_eq (B.a_yg y g') Module.finrank_pos (symVol_zero A y g') j
          · rfl
      _ = (ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) -
            (ordinary B.p s - symVol A y g' s) := by
          simpa only [PrimeSplit.increment] using
            sum_ite_increment_telescope (fun t => ordinary B.p t - symVol A y g' t) s
  have hstep2 : (Module.finrank ℚ E : ℝ) * ordinary B.p s =
      ∑ _g' : Gal(E/ℚ), ordinary B.p s := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_gal]
  have hmul : (Module.finrank ℚ E : ℝ) * Real.log |(B.jointFactor y s : ℝ)| ≤
      (Module.finrank ℚ E : ℝ) * (R_p + meshMaxVol A) := by
    rw [B.log_abs_jointFactor y s, B.log_abs_step1Prod y s, mul_add, Finset.mul_sum]
    have hsum_le : (∑ g' : Gal(E/ℚ), ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) +
          symVol A y g' s)) ≤ (Module.finrank ℚ E : ℝ) * (R_p + meshMaxVol A) := by
      calc (∑ g' : Gal(E/ℚ), ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) +
            symVol A y g' s))
          ≤ ∑ _g' : Gal(E/ℚ), (R_p + meshMaxVol A) := by
            refine Finset.sum_le_sum fun g' _ => ?_
            have h1 : ordinary B.p (Fin.last _) ≤ R_p := hRp
            have h2 := symVol_nonneg A y g' (Fin.last _)
            have h3 := symVol_le_meshMaxVol A y g' s
            linarith only [h1, h2, h3]
        _ = (Module.finrank ℚ E : ℝ) * (R_p + meshMaxVol A) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_gal]
    have hcomb : (∑ g' : Gal(E/ℚ), (Module.finrank ℚ E : ℝ) * ∑ j : Fin (Fintype.card J_sym),
          if s.val ≤ j.val then ∑ i : Fin ((B.a_yg y g').n j),
            Real.log (((B.a_yg y g').p j i).val : ℝ) else 0) +
          (Module.finrank ℚ E : ℝ) * ordinary B.p s ≤
        ∑ g' : Gal(E/ℚ), ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) +
          symVol A y g' s) := by
      have hrw : ∑ g' : Gal(E/ℚ), ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) +
            symVol A y g' s) =
          (∑ g' : Gal(E/ℚ), ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) -
            (ordinary B.p s - symVol A y g' s))) + ∑ _g' : Gal(E/ℚ), ordinary B.p s := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g' _ => by ring
      rw [hrw]
      exact add_le_add hstep1 hstep2.le
    exact hcomb.trans hsum_le
  exact (mul_le_mul_iff_right₀ hd_pos).mp hmul

theorem GridAllocBase.coordProd_abs_le [Nonempty (Parts X Z₀)]
    {R_p : ℝ} (hRp_nn : 0 ≤ R_p) (hRp : Real.log ((B.p (some (Fin.last _))).val : ℝ) ≤ R_p)
    (a : History G (Fin m₁)) (q : Fin G → Fin (r₄Card J_sym n_coord)) (y : Parts X Z₀) :
    |(B.coordProd a q y : ℝ)| ≤ Real.exp ((G : ℝ) * (R_p + meshMaxVol A)) := by
  have hlog : Real.log |(B.coordProd a q y : ℝ)| ≤ (G : ℝ) * (R_p + meshMaxVol A) := by
    have hprod : |(B.coordProd a q y : ℝ)| =
        ∏ r : Fin G, |((match a r with
          | none => (1 : ℤ)
          | some _ => B.jointFactor y (symOf B.e_rk (q r)) : ℤ) : ℝ)| := by
      unfold GridAllocBase.coordProd
      push_cast
      rw [Finset.abs_prod]
    have hne : ∀ r : Fin G, |((match a r with
        | none => (1 : ℤ)
        | some _ => B.jointFactor y (symOf B.e_rk (q r)) : ℤ) : ℝ)| ≠ 0 := fun r => by
      cases a r
      · simp
      · exact abs_ne_zero.mpr (by
          exact_mod_cast Int.natAbs_ne_zero.mp
            (Nat.pos_iff_ne_zero.mp (B.jointFactor_natAbs_pos y _)))
    rw [hprod, Real.log_prod (fun r _ => hne r)]
    calc (∑ r : Fin G, Real.log |((match a r with
          | none => (1 : ℤ)
          | some _ => B.jointFactor y (symOf B.e_rk (q r)) : ℤ) : ℝ)|)
        ≤ ∑ _r : Fin G, (R_p + meshMaxVol A) := by
          refine Finset.sum_le_sum fun r _ => ?_
          cases a r
          · simp only [Int.cast_one, abs_one, Real.log_one]
            exact add_nonneg hRp_nn (meshMaxVol_nonneg A)
          · exact B.jointFactor_log_le hRp y _
      _ = (G : ℝ) * (R_p + meshMaxVol A) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < |(B.coordProd a q y : ℝ)| :=
    abs_pos.mpr (by
      exact_mod_cast Int.natAbs_ne_zero.mp (Nat.pos_iff_ne_zero.mp (B.coordProd_natAbs_pos a q y)))
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr hlog

theorem GridPassEnv.jointPasses_growth_le [Nonempty (Parts X Z₀)]
    (P : GridPassEnv B)
    {R_p : ℝ} (hRp_nn : 0 ≤ R_p)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z₀) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    (r : Fin G) (z : Fin m₁) (v : Fin (r₄Card J_sym n_coord)) :
    let b_std := RingOfIntegers.basis E
    let C_b := (exists_basis_arch_const b_std).choose
    let G_pass := Real.log (max 1 C_b) + R_p + max 0 C_alloc + Shadow.multCost b_std + Real.log 2
    increase (P.jointPasses r z v) b_std ≤ ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * G_pass := by
  intro b_std C_b G_pass
  have hCb_ge : 1 ≤ C_b := (exists_basis_arch_const b_std).choose_spec.1
  have hmult_nn : 0 ≤ Shadow.multCost b_std := multCost_nonneg' b_std
  have hlogCb_nn : 0 ≤ Real.log (max 1 C_b) := Real.log_nonneg (le_max_left _ _)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hG_nn : 0 ≤ G_pass := by dsimp only [G_pass]; linarith [le_max_left (0 : ℝ) C_alloc]
  have hmem : ∀ a' ∈ P.jointPasses r z v, Output.growth b_std a' ≤ G_pass := by
    intro a' ha'
    have hd : digitSize b_std a' ≤ R_p :=
      (standard_digit a').trans (P.jointPasses_resPrime_log_le hR_s hR_a ha')
    have hf : factorSize b_std a' ≤ Real.log (max 1 C_b) + R_p + max 0 C_alloc := by
      unfold factorSize
      have hexp_nn : 0 ≤ Real.exp (R_p + max 0 C_alloc) := (Real.exp_pos _).le
      have hrad := radius_le_of_norm b_std (fun j (_ : Fin 1) => (a'.s j).factor) hexp_nn
        (fun j _ τ => P.jointPasses_factor_norm_le hRp_nn hR_s hR_a ha' j τ)
      have hle : max 1 (C_b * Real.exp (R_p + max 0 C_alloc)) ≤
          max 1 C_b * Real.exp (R_p + max 0 C_alloc) := by
        refine max_le ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hexp_nn)
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ max 1 C_b * Real.exp (R_p + max 0 C_alloc) :=
            mul_le_mul (le_max_left _ _) (Real.one_le_exp (add_nonneg hRp_nn (le_max_left _ _)))
              zero_le_one (le_trans zero_le_one (le_max_left _ _))
      have hpos1 : 0 < max 1 (C_b * Real.exp (R_p + max 0 C_alloc)) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hposCb : 0 < max 1 C_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hlog_le : Real.log (max 1 (C_b * Real.exp (R_p + max 0 C_alloc))) ≤
          Real.log (max 1 C_b) + R_p + max 0 C_alloc := by
        calc Real.log (max 1 (C_b * Real.exp (R_p + max 0 C_alloc)))
            ≤ Real.log (max 1 C_b * Real.exp (R_p + max 0 C_alloc)) :=
              Real.log_le_log hpos1 hle
          _ = Real.log (max 1 C_b) + (R_p + max 0 C_alloc) := by
              rw [Real.log_mul hposCb.ne' (Real.exp_pos _).ne', Real.log_exp]
          _ = Real.log (max 1 C_b) + R_p + max 0 C_alloc := by ring
      exact hrad.trans hlog_le
    unfold Output.growth
    have hmax : max (factorSize b_std a' + Shadow.multCost b_std) (digitSize b_std a') ≤
        Real.log (max 1 C_b) + R_p + max 0 C_alloc + Shadow.multCost b_std :=
      max_le (add_le_add hf le_rfl) (by linarith [le_max_left (0 : ℝ) C_alloc])
    linarith
  unfold Output.increase
  calc ((P.jointPasses r z v).map (fun a' => growth b_std a')).sum
      ≤ ((P.jointPasses r z v).map (fun a' => growth b_std a')).length * G_pass :=
        (List.sum_le_length_nsmul _ G_pass (fun x hx => by
          rcases List.mem_map.mp hx with ⟨a', ha', rfl⟩
          exact hmem a' ha')).trans_eq (nsmul_eq_mul _ _)
    _ = ((P.jointPasses r z v).length : ℝ) * G_pass := by rw [List.length_map]
    _ ≤ ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * G_pass := by
        gcongr
        exact P.jointPasses_length_le r z v

theorem GridPassEnv.coordTape_size_le [Nonempty (Parts X Z₀)]
    (P : GridPassEnv B)
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E} {d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X) Z₀ n_kit d_kit C_kit ε_kit)
    (f_sec : Parts X Z₀ → Sector)
    (a₀ b₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ)
    {R_p A_q_max : ℝ} (hRp_nn : 0 ≤ R_p) (hAq_nn : 0 ≤ A_q_max)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z₀) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    (hAq : ∀ q, Pool.amount v_kit T_kit n_kit
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * d_kit)
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * a₀ q)
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * b₀ q) ≤ A_q_max)
    (a : History G (Fin m₁)) (q : Fin G → Fin (r₄Card J_sym n_coord)) :
    let init₀ := multiLeafInitTape r_kit f_sec B.t_top a₀ b₀
    let b_std := RingOfIntegers.basis E
    let C_b := (exists_basis_arch_const b_std).choose
    let B_arch := basisSumSup E
    let W_tape := Real.log (max 1 (C_b * (max 1 C_kit +
      (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch))) +
      (G : ℝ) * (R_p + meshMaxVol A) + A_q_max +
      (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p)
    size b_std (coordTape init₀ P.jointPasses a q) ≤ W_tape := by
  intro init₀ b_std C_b B_arch W_tape
  have hCb_ge : 1 ≤ C_b := (exists_basis_arch_const b_std).choose_spec.1
  have hBarch_nn : 0 ≤ B_arch := Finset.sum_nonneg fun τ _ => basisSum_nonneg E τ
  have hW_nn : 0 ≤ W_tape := by
    dsimp only [W_tape]
    have h1 : 0 ≤ Real.log (max 1 (C_b * (max 1 C_kit +
        (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch))) :=
      Real.log_nonneg (le_max_left _ _)
    have h2 : 0 ≤ (G : ℝ) * (R_p + meshMaxVol A) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg hRp_nn (meshMaxVol_nonneg A))
    have h3 : 0 ≤ ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hRp_nn (le_max_left _ _))) hRp_nn
    linarith
  have hU₀ : ∀ (y : Parts X Z₀) (i_k : Fin n_kit) (τ : E →+* ℂ) (x₀ : (init₀ q).X),
      ‖τ ((init₀ q).f (y, i_k) x₀)‖ ≤ max 1 C_kit * Real.exp A_q_max := by
    intro y i_k τ x₀
    have harch := r_kit.signal_arch y (a₀ q) (b₀ q) (x₀ y) i_k τ
    have hpor_le : portion y ≤ 1 := by
      have hsub := Finset.single_le_sum (f := portion) (fun l _ => (portion_pos l).le) (Finset.mem_univ y)
      rwa [Erdos137.Up.portions (Bool × Erdos137.Relative.Cell X) Z₀] at hsub
    have hA_nn : 0 ≤ Pool.amount v_kit T_kit n_kit
        (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * d_kit)
        (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * a₀ q)
        (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * b₀ q) := by
      dsimp only [Pool.amount, Shear.unitWidth]
      exact add_nonneg (Real.log_natCast_nonneg _)
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _))
    have hexp : Real.exp (portion y * Pool.amount v_kit T_kit n_kit
        (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * d_kit)
        (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * a₀ q)
        (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * b₀ q)) ≤ Real.exp A_q_max := by
      exact Real.exp_le_exp.mpr ((mul_le_of_le_one_left hA_nn hpor_le).trans (hAq q))
    change ‖τ (r_kit.signal y (a₀ q) (b₀ q) (x₀ y) i_k)‖ ≤ _
    exact harch.trans (mul_le_mul (le_max_right _ _) hexp (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _)))
  have hRp_last : Real.log ((B.p (some (Fin.last _))).val : ℝ) ≤ R_p := hR_s (Fin.last _)
  have hM_norm : ∀ (z_pos : Parts X Z₀ × Fin n_kit) (x : (coordTape init₀ P.jointPasses a q).X)
      (τ : E →+* ℂ),
      ‖τ ((coordTape init₀ P.jointPasses a q).f z_pos x)‖ ≤ Real.exp (W_tape) / C_b := by
    intro ⟨y, i_k⟩ x τ
    have hf := P.coordTape_f_norm_le hRp_nn hR_s hR_a init₀ a q y i_k τ (hU₀ y i_k τ) x
    have hcp := B.coordProd_abs_le hRp_nn hRp_last a q y
    have hbas := basisSum_le_basisSumSup τ
    have hexp2 : (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) * Real.exp R_p =
        Real.exp (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
    have hE2_nn : 0 ≤ ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hRp_nn (le_max_left _ _))) hRp_nn
    let E_exp := A_q_max + (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p)
    have h1 : Real.exp A_q_max ≤ Real.exp E_exp := Real.exp_le_exp.mpr (by linarith)
    have h2 : (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) * Real.exp R_p ≤
        Real.exp E_exp := by
      rw [hexp2]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsum_bd :
        max 1 C_kit * Real.exp A_q_max +
          (G : ℝ) * (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
            (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
            (Real.exp R_p * basisSum E τ)) ≤
        (max 1 C_kit + (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch) * Real.exp E_exp := by
      have hterm2 :
          (G : ℝ) * (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
            (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
            (Real.exp R_p * basisSum E τ)) ≤
          ((G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch) * Real.exp E_exp := by
        calc (G : ℝ) * (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) *
              (Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) *
              (Real.exp R_p * basisSum E τ))
            = (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * basisSum E τ *
                ((Real.exp (R_p + max 0 C_alloc)) ^ (fillerCount A B.a_yg + 1) * Real.exp R_p) := by
              ring
          _ ≤ (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch * Real.exp E_exp :=
              mul_le_mul (mul_le_mul_of_nonneg_left hbas (by positivity)) h2 (by positivity) (by positivity)
      have hterm1 : max 1 C_kit * Real.exp A_q_max ≤ max 1 C_kit * Real.exp E_exp :=
        mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one (le_max_left _ _))
      linarith
    have hcoeff_bd : max 1 C_kit + (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch ≤
        max 1 (C_b * (max 1 C_kit + (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch)) / C_b := by
      rw [le_div_iff₀ (zero_lt_one.trans_le hCb_ge), mul_comm _ C_b]
      exact le_max_right _ _
    have hlog_pos : 0 < max 1 (C_b * (max 1 C_kit +
        (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hexp_eq : Real.exp W_tape / C_b =
        (max 1 (C_b * (max 1 C_kit + (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch)) / C_b) *
          (Real.exp ((G : ℝ) * (R_p + meshMaxVol A)) * Real.exp E_exp) := by
      have hW_split : W_tape =
          Real.log (max 1 (C_b * (max 1 C_kit + (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch))) +
            ((G : ℝ) * (R_p + meshMaxVol A) + E_exp) := by
        dsimp only [W_tape, E_exp]
        ring
      rw [hW_split, Real.exp_add, Real.exp_add, Real.exp_log hlog_pos]
      ring
    rw [hexp_eq]
    refine hf.trans ?_
    calc |(B.coordProd a q y : ℝ)| * _
        ≤ Real.exp ((G : ℝ) * (R_p + meshMaxVol A)) *
            ((max 1 C_kit + (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch) * Real.exp E_exp) :=
          mul_le_mul hcp hsum_bd
            (add_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.exp_pos _).le)
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                (pow_nonneg (Real.exp_pos _).le _)) (mul_nonneg (Real.exp_pos _).le (basisSum_nonneg E τ)))))
            (Real.exp_pos _).le
      _ ≤ _ := by
          rw [← mul_assoc, mul_comm (Real.exp ((G : ℝ) * (R_p + meshMaxVol A))), mul_assoc]
          exact mul_le_mul_of_nonneg_right hcoeff_bd (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have _ : Finite (coordTape init₀ P.jointPasses a q).X := inferInstance
  unfold Output.size
  refine Shadow.radius_le b_std _ hW_nn fun ⟨z_pos, x⟩ _ s => ?_
  have hCb := (exists_basis_arch_const b_std).choose_spec.2
  have h1 := hCb ((coordTape init₀ P.jointPasses a q).f z_pos x) (Real.exp W_tape / C_b)
    (hM_norm z_pos x) s
  rwa [mul_div_cancel₀ _ (zero_lt_one.trans_le hCb_ge).ne'] at h1

theorem coordTape_top_ge {K ι₀ P : Type} [Field K] [NumberField K] [Fintype ι₀]
    {S₀ : ι₀ → Sector} {t_top : ℝ} {p₀ : PUnit.{1} → P → Fin n_kit → ι₀}
    (u : Tape K ι₀ S₀ t_top) (hzero : IsEmpty u.U)
    (ys : List (Pass K ι₀ p₀ t_top)) {top : ℝ} (htop : top ≤ t_top) :
    ∀ i : (play u ys).U, top ≤ (play u ys).top i := by
  have hgen : ∀ (v : Tape K ι₀ S₀ t_top), (∀ i : v.U, top ≤ v.top i) →
      ∀ (zs : List (Pass K ι₀ p₀ t_top)) (i : (play v zs).U), top ≤ (play v zs).top i := by
    intro v hv zs
    induction zs generalizing v with
    | nil => exact hv
    | cons a zs ih =>
      intro i
      refine ih (append v a) (fun j => ?_) i
      cases j with
      | inl j => exact hv j
      | inr _ => exact htop
  exact hgen u (fun i => (hzero.false i).elim) ys

theorem GridPassEnv.coordTape_allowance_le [Nonempty (Parts X Z₀)]
    (P : GridPassEnv B)
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {d₀ d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X) Z₀ n_kit d_kit C_kit ε_kit)
    (hC_nn : 0 ≤ C_kit) [NeZero n_kit]
    (hz : Z₀ + 1 = 2 ^ d₀) (η H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Erdos137.Relative.Cell X) Z₀ d₀)) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f)
    (a₀ b₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ)
    {R_p A_q_max : ℝ} (hRp_nn : 0 ≤ R_p) (hAq_nn : 0 ≤ A_q_max)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z₀) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    (hAq : ∀ q, Pool.amount v_kit T_kit n_kit
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * d_kit)
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * a₀ q)
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * b₀ q) ≤ A_q_max)
    (a : History G (Fin m₁)) (q : Fin G → Fin (r₄Card J_sym n_coord)) :
    let F₀ := constFactory E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
    let F_impl := multiLeafFactory r_kit F₀
    let f_sec := partsLeafSectors X Z₀ d₀ η hz hN
    let init₀ := multiLeafInitTape r_kit f_sec B.t_top a₀ b₀
    let b_std := RingOfIntegers.basis E
    let C_b := (exists_basis_arch_const b_std).choose
    let B_arch := basisSumSup E
    let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
    let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
    let M_init := W_mat + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1)
    let M_inc := Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
      2 * (W_δ + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1))
    let W_tape := Real.log (max 1 (C_b * (max 1 C_kit +
      (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch))) +
      (G : ℝ) * (R_p + meshMaxVol A) + A_q_max +
      (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p)
    let W_q := (Fintype.card (Parts X Z₀) : ℝ) * (W_tape + M_init + M_inc + 3 * ℓ_f)
    (coordTape init₀ P.jointPasses a q).allowance F_impl (pairProj (Parts X Z₀) n_kit) ≤
      (n_kit : ℝ) * ((Fintype.card (Parts X Z₀) : ℝ) *
        levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
        (2 * W_q + 48) * Real.exp (-ℓ_f / 4)) := by
  intro F₀ F_impl f_sec init₀ b_std C_b B_arch W_mat W_δ M_init M_inc W_tape W_q
  have hW_nn : 0 ≤ W_tape := by
    dsimp only [W_tape]
    have h1 : 0 ≤ Real.log (max 1 (C_b * (max 1 C_kit +
        (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch))) :=
      Real.log_nonneg (le_max_left _ _)
    have h2 : 0 ≤ (G : ℝ) * (R_p + meshMaxVol A) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg hRp_nn (meshMaxVol_nonneg A))
    have h3 : 0 ≤ ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hRp_nn (le_max_left _ _))) hRp_nn
    have hBarch_nn : 0 ≤ B_arch := Finset.sum_nonneg fun τ _ => basisSum_nonneg E τ
    linarith
  have hsize := P.coordTape_size_le r_kit f_sec a₀ b₀ hRp_nn hAq_nn hR_s hR_a hAq a q
  have hall := allowance_le (coordTape init₀ P.jointPasses a q) F_impl (pairProj (Parts X Z₀) n_kit) hsize
  exact hall.trans (output_circuit_multiLeafFactory_le r_kit hC_nn hz η H_f ℓ_f hN hH hℓ W_tape hW_nn)

set_option maxHeartbeats 1800000 in
theorem GridPassEnv.coordTape_step_total_le [Nonempty (Parts X Z₀)] [DecidableEq J_sym]
    (P : GridPassEnv B)
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {d₀ d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X) Z₀ n_kit d_kit C_kit ε_kit)
    (hC_nn : 0 ≤ C_kit) [NeZero n_kit]
    (hz : Z₀ + 1 = 2 ^ d₀) (η H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Erdos137.Relative.Cell X) Z₀ d₀)) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f)
    (ht₀ : 0 ≤ B.t_top)
    (a₀ b₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ)
    {R_p A_q_max : ℝ} (hRp_nn : 0 ≤ R_p) (hAq_nn : 0 ≤ A_q_max)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z₀) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    (hAq : ∀ q, Pool.amount v_kit T_kit n_kit
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * d_kit)
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * a₀ q)
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * b₀ q) ≤ A_q_max)
    {p_site : Fin G} {a : History G (Fin m₁)} (hf : Filled p_site.val a)
    (s' : Fin m₁) (q : Fin G → Fin (r₄Card J_sym n_coord)) :
    let F₀ := constFactory E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
    let F_impl := multiLeafFactory r_kit F₀
    let f_sec := partsLeafSectors X Z₀ d₀ η hz hN
    let init₀ := multiLeafInitTape r_kit f_sec B.t_top a₀ b₀
    let J := partsJ X Z₀ d₀ η hz hN
    let b_std := RingOfIntegers.basis E
    let C_b := (exists_basis_arch_const b_std).choose
    let B_arch := basisSumSup E
    let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
    let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
    let M_init := W_mat + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1)
    let M_inc := Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
      2 * (W_δ + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1))
    let W_tape := Real.log (max 1 (C_b * (max 1 C_kit +
      (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch))) +
      (G : ℝ) * (R_p + meshMaxVol A) + A_q_max +
      (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p)
    let G_pass := Real.log (max 1 C_b) + R_p + max 0 C_alloc + Shadow.multCost b_std + Real.log 2
    let W_step := W_tape + ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * G_pass
    let tagMax := (Fintype.card (Parts X Z₀) * Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s +
      fillerCount A B.a_yg + 1) * 3
    let L_tag := (((G + 1) * (fillerCount A B.a_yg + 1) * tagMax : ℕ) : ℝ)
    let W_q := (Fintype.card (Parts X Z₀) : ℝ) * (W_step + M_init + M_inc + 3 * ℓ_f)
    total F_impl (coordTape init₀ P.jointPasses a q) (P.jointPasses p_site s' (q p_site)) ≤
      (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * ((Fintype.card (Parts X Z₀) : ℝ) *
        levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
        (2 * W_q + 48) * Real.exp (-ℓ_f / 4) / J.mass +
        Calendar.eps G * L_tag * multiplier F_impl R_p W_step) +
        L_tag * (3 * Calendar.eps G * B.t_top)) *
      ((n_kit : ℝ) * J.mass) := by
  intro F₀ F_impl f_sec init₀ J b_std C_b B_arch W_mat W_δ M_init M_inc W_tape G_pass W_step
    tagMax L_tag W_q
  let u := coordTape init₀ P.jointPasses a q
  let ds := P.jointPasses p_site s' (q p_site)
  have hCb_ge : 1 ≤ C_b := (exists_basis_arch_const b_std).choose_spec.1
  have hBarch_nn : 0 ≤ B_arch := Finset.sum_nonneg fun τ _ => basisSum_nonneg E τ
  have hmult_nn : 0 ≤ Shadow.multCost b_std := multCost_nonneg' b_std
  have hW_nn : 0 ≤ W_tape := by
    dsimp only [W_tape]
    have h1 : 0 ≤ Real.log (max 1 (C_b * (max 1 C_kit +
        (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch))) :=
      Real.log_nonneg (le_max_left _ _)
    have h2 : 0 ≤ (G : ℝ) * (R_p + meshMaxVol A) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg hRp_nn (meshMaxVol_nonneg A))
    have h3 : 0 ≤ ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hRp_nn (le_max_left _ _))) hRp_nn
    linarith
  have hG_nn : 0 ≤ G_pass := by
    dsimp only [G_pass]
    have : 0 ≤ Real.log (max 1 C_b) := Real.log_nonneg (le_max_left _ _)
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [le_max_left (0 : ℝ) C_alloc]
  have hWstep_nn : 0 ≤ W_step := add_nonneg hW_nn (mul_nonneg (Nat.cast_nonneg _) hG_nn)
  have hL_nn : 0 ≤ L_tag := Nat.cast_nonneg _
  have hδ_nn : 0 ≤ Calendar.eps G := (Calendar.eps_pos G).le
  have hJ_pos : 0 < J.mass := by
    dsimp only [J]
    rw [partsJ_mass]
    have := hN.pos
    positivity
  have hsz_u : size F_impl.b u ≤ W_tape :=
    P.coordTape_size_le r_kit f_sec a₀ b₀ hRp_nn hAq_nn hR_s hR_a hAq a q
  have hinc_ds : increase ds F_impl.b ≤ ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * G_pass :=
    P.jointPasses_growth_le hRp_nn hR_s hR_a p_site s' (q p_site)
  have hu_bound : W_tape + increase ds F_impl.b ≤ W_step := by
    dsimp only [W_step]
    linarith
  have htag_le : ∀ (r' : Fin G) (z' : Fin m₁) (v' : Fin (r₄Card J_sym n_coord))
      (a' : Pass E (Parts X Z₀ × Fin n_kit) (pairProj (Parts X Z₀) n_kit) B.t_top),
      a' ∈ P.jointPasses r' z' v' →
      (∑ j : Parts X Z₀ × Fin n_kit, ∑ i : a'.ix j, a'.tiles.n j i) ≤ n_kit * tagMax := by
    intro r' z' v' a' ha'
    unfold GridPassEnv.jointPasses at ha'
    split_ifs at ha' with hv0
    · rw [List.mem_append, List.mem_singleton] at ha'
      rcases ha' with ha1 | rfl
      · obtain ⟨idx, hgrp, rfl⟩ := P.step1Passes_mem ha1
        refine (P.step1PassAt_tag_count_le r' idx hgrp).trans ?_
        calc 3 * n_kit = n_kit * 3 := by ring
          _ ≤ n_kit * tagMax := Nat.mul_le_mul_left n_kit (by dsimp only [tagMax]; omega)
      · refine (P.step2Pass_tag_count_le r' ⟨0, B.hm₁.pos⟩ 0).trans ?_
        exact Nat.mul_le_mul_left n_kit (by dsimp only [tagMax]; omega)
    · rw [List.mem_append, List.mem_singleton] at ha'
      rcases ha' with ha1 | rfl
      · obtain ⟨idx, hgrp, rfl⟩ := P.step1Passes_mem ha1
        refine (P.step1PassAt_tag_count_le r' idx hgrp).trans ?_
        calc 3 * n_kit = n_kit * 3 := by ring
          _ ≤ n_kit * tagMax := Nat.mul_le_mul_left n_kit (by dsimp only [tagMax]; omega)
      · refine (P.step2Pass_tag_count_le r' z' (symOf B.e_rk v')).trans ?_
        exact Nat.mul_le_mul_left n_kit (by dsimp only [tagMax]; omega)
  have hmc_le : markerCount u ds ≤ L_tag * (n_kit : ℝ) := by
    dsimp only [u, coordTape]
    rw [play_count]
    have hcard0 : Fintype.card (init₀ q).U = 0 := by
      have : IsEmpty (init₀ q).U := multiLeafInitTape_empty r_kit f_sec B.t_top a₀ b₀ q
      exact Fintype.card_eq_zero
    have hm_eq : markerCount (init₀ q) (coordSeq P.jointPasses a q ++ ds) =
        ((coordSeq P.jointPasses a q ++ ds).map
          (fun b' => ∑ j : Parts X Z₀ × Fin n_kit, ∑ i : b'.ix j, b'.tiles.n j i)).sum := by
      simp [markerCount, hcard0]
    have hmem_all : ∀ a' ∈ coordSeq P.jointPasses a q ++ ds,
        (∑ j : Parts X Z₀ × Fin n_kit, ∑ i : a'.ix j, a'.tiles.n j i) ≤ n_kit * tagMax := by
      intro a' ha'
      rw [List.mem_append] at ha'
      rcases ha' with h1 | h2
      · rw [coordSeq_eq_coordBlocksUp_flatten, List.mem_flatten] at h1
        rcases h1 with ⟨blk, hblk, ha'1⟩
        rcases coordBlocksUp_mem P.jointPasses a q G hblk with rfl | ⟨r', z', _, _, rfl⟩
        · simp at ha'1
        · exact htag_le r' z' (q r') a' ha'1
      · exact htag_le p_site s' (q p_site) a' h2
    have hlen_all : (coordSeq P.jointPasses a q ++ ds).length ≤ (G + 1) * (fillerCount A B.a_yg + 1) := by
      rw [List.length_append]
      calc (coordSeq P.jointPasses a q).length + ds.length
          ≤ G * (fillerCount A B.a_yg + 1) + (fillerCount A B.a_yg + 1) :=
            Nat.add_le_add (P.coordSeq_length_le a q) (P.jointPasses_length_le p_site s' (q p_site))
        _ = (G + 1) * (fillerCount A B.a_yg + 1) := by ring
    have hnat : markerCount (init₀ q) (coordSeq P.jointPasses a q ++ ds) ≤
        ((G + 1) * (fillerCount A B.a_yg + 1) * tagMax) * n_kit := by
      rw [hm_eq]
      calc ((coordSeq P.jointPasses a q ++ ds).map
            (fun b' => ∑ j : Parts X Z₀ × Fin n_kit, ∑ i : b'.ix j, b'.tiles.n j i)).sum
          ≤ (coordSeq P.jointPasses a q ++ ds).length * (n_kit * tagMax) := by
            simpa only [List.length_map, smul_eq_mul] using
              List.sum_le_length_nsmul
                ((coordSeq P.jointPasses a q ++ ds).map
                  (fun b' => ∑ j : Parts X Z₀ × Fin n_kit, ∑ i : b'.ix j, b'.tiles.n j i))
                (n_kit * tagMax)
                (fun x hx => by
                  rcases List.mem_map.mp hx with ⟨a', ha', rfl⟩
                  exact hmem_all a' ha')
        _ ≤ ((G + 1) * (fillerCount A B.a_yg + 1)) * (n_kit * tagMax) :=
            Nat.mul_le_mul_right _ hlen_all
        _ = ((G + 1) * (fillerCount A B.a_yg + 1) * tagMax) * n_kit := by ring
    dsimp only [L_tag]
    exact_mod_cast hnat
  have hl_bound : accumulated u load + freshMass ds (fun p => f_sec p.1) ≤
      L_tag * (n_kit * (Fintype.card PUnit.{1} : ℝ) * J.mass) := by
    rw [mass_count u ds (S := fun p => f_sec p.1) (ω := J.mass) (fun p => by
      dsimp only [f_sec, J]
      exact (partsLeafSectors_mass X Z₀ d₀ η hz hN p.1).trans (partsJ_mass X Z₀ d₀ η hz hN).symm)]
    have hcard1 : (Fintype.card PUnit.{1} : ℝ) = 1 := by simp
    rw [hcard1, mul_one]
    calc (markerCount u ds : ℝ) * J.mass ≤ (L_tag * (n_kit : ℝ)) * J.mass :=
          mul_le_mul_of_nonneg_right hmc_le hJ_pos.le
      _ = L_tag * ((n_kit : ℝ) * J.mass) := by ring
  have hwin : Windows u ds G := by
    have hw_upd := P.jointPasses_windows init₀
      (multiLeafInitTape_empty r_kit f_sec B.t_top a₀ b₀)
      (Function.update a p_site (some s')) q
    rw [coordSeq_update P.jointPasses hf s' q] at hw_upd
    exact play_windows (init₀ q) (coordSeq P.jointPasses a q) ds hw_upd
  obtain ⟨hold, ho, hh⟩ := hwin
  have hb_primes : ∀ a' ∈ ds, Real.log (a'.v.resPrime.val : ℝ) ≤ R_p :=
    fun a' ha' => P.jointPasses_resPrime_log_le hR_s hR_a ha'
  have htot := total_le u ds F_impl hsz_u
  rw [budget_eq_mixed] at htot
  have hsc := scaled u ds F_impl ht₀ hδ_nn hW_nn hJ_pos hu_bound hl_bound hold ho hb_primes hh
  have hq_le := output_quote_multiLeafFactory_le r_kit hC_nn hz η H_f ℓ_f hN hH hℓ
    R_p W_step L_tag B.t_top (Calendar.eps G) ds.length hWstep_nn hL_nn ht₀ hδ_nn
  have hds_len : (ds.length : ℝ) ≤ ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) := by
    exact_mod_cast P.jointPasses_length_le p_site s' (q p_site)
  have hmult_nn : 0 ≤ Output.multiplier F_impl R_p W_step := by
    unfold Output.multiplier
    have harch_nn : 0 ≤ archLoss F_impl.b := archLoss_nonneg F_impl.b
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hdim_nn : 0 ≤ (Module.finrank ℚ E : ℝ) := Nat.cast_nonneg _
    have hA : 0 ≤ W_step + archLoss F_impl.b + Real.log 2 / 2 := by linarith
    exact add_nonneg hRp_nn (mul_nonneg (by linarith) hdim_nn)
  have hterm_nn : 0 ≤ (Fintype.card (Parts X Z₀) : ℝ) *
      levelTop H_f (Fintype.card (Parts X Z₀)) *
      (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
      (2 * W_q + 48) * Real.exp (-ℓ_f / 4) / J.mass +
      Calendar.eps G * L_tag * multiplier F_impl R_p W_step := by
    have hlt_nn : 0 ≤ levelTop H_f (Fintype.card (Parts X Z₀)) := by unfold levelTop; positivity
    have hWmat_nn : 0 ≤ W_mat := Real.log_nonneg (le_max_left _ _)
    have hWδ_nn : 0 ≤ W_δ := Real.log_nonneg (le_max_left _ _)
    have hlogn_nn : 0 ≤ Real.log ((n_kit : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n_kit by positivity])
    have hlogn2_nn : 0 ≤ Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n_kit * n_kit : ℕ) by positivity])
    have hWq_nn : 0 ≤ W_q := by dsimp only [W_q, M_init, M_inc]; positivity
    positivity
  have hcard1 : (Fintype.card PUnit.{1} : ℝ) = 1 := by simp
  have htot' : total F_impl u ds ≤ quote F_impl R_p W_step L_tag J.mass B.t_top (Calendar.eps G) ds.length *
      ((n_kit : ℝ) * J.mass) := by
    have h := htot.trans hsc
    rwa [hcard1, mul_one] at h
  refine htot'.trans ?_
  refine mul_le_mul_of_nonneg_right (hq_le.trans ?_) (by positivity)
  gcongr

theorem GridPassEnv.globalPackets_step_cost_le [Nonempty (Parts X Z₀)] [DecidableEq J_sym]
    (P : GridPassEnv B)
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {d₀ d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X) Z₀ n_kit d_kit C_kit ε_kit)
    (hC_nn : 0 ≤ C_kit) [NeZero n_kit]
    (hz : Z₀ + 1 = 2 ^ d₀) (η H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Erdos137.Relative.Cell X) Z₀ d₀)) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f)
    (ht₀ : 0 ≤ B.t_top)
    (a₀ b₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ)
    {R_p A_q_max ϵ : ℝ} (hRp_nn : 0 ≤ R_p) (hAq_nn : 0 ≤ A_q_max)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z₀) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    (hAq : ∀ q, Pool.amount v_kit T_kit n_kit
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * d_kit)
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * a₀ q)
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * b₀ q) ≤ A_q_max)
    (hϵ_quote :
      let F₀ := constFactory E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
      let F_impl := multiLeafFactory r_kit F₀
      let J := partsJ X Z₀ d₀ η hz hN
      let b_std := RingOfIntegers.basis E
      let C_b := (exists_basis_arch_const b_std).choose
      let B_arch := basisSumSup E
      let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
      let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
      let M_init := W_mat + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1)
      let M_inc := Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
        2 * (W_δ + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1))
      let W_tape := Real.log (max 1 (C_b * (max 1 C_kit +
        (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch))) +
        (G : ℝ) * (R_p + meshMaxVol A) + A_q_max +
        (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p)
      let G_pass := Real.log (max 1 C_b) + R_p + max 0 C_alloc + Shadow.multCost b_std + Real.log 2
      let W_step := W_tape + ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * G_pass
      let tagMax := (Fintype.card (Parts X Z₀) * Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s +
        fillerCount A B.a_yg + 1) * 3
      let L_tag := (((G + 1) * (fillerCount A B.a_yg + 1) * tagMax : ℕ) : ℝ)
      let W_q := (Fintype.card (Parts X Z₀) : ℝ) * (W_step + M_init + M_inc + 3 * ℓ_f)
      ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * ((Fintype.card (Parts X Z₀) : ℝ) *
        levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
        (2 * W_q + 48) * Real.exp (-ℓ_f / 4) / J.mass +
        Calendar.eps G * L_tag * multiplier F_impl R_p W_step) +
        L_tag * (3 * Calendar.eps G * B.t_top) ≤ ϵ) :
    let F₀ := constFactory E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
    let F_impl := multiLeafFactory r_kit F₀
    let f_sec := partsLeafSectors X Z₀ d₀ η hz hN
    let init₀ := multiLeafInitTape r_kit f_sec B.t_top a₀ b₀
    let J := partsJ X Z₀ d₀ η hz hN
    ∀ p' : Fin G, ∀ a' : History G (Fin m₁), Filled p'.val a' →
      ∀ s' : Fin m₁, ∀ i : Fin (r₄Card J_sym n_coord),
      P.jointPasses p' s' i = [] ∨
        ∑ w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p' ⟨0, NeZero.pos _⟩,
          total F_impl (coordTape init₀ P.jointPasses a' (sliceWord p' ⟨0, NeZero.pos _⟩ i w))
            (P.jointPasses p' s' i) ≤
          ϵ * Calibration.pageScale (m := fun _ : Fin G => r₄Card J_sym n_coord)
            p' ⟨0, NeZero.pos _⟩ n_kit J.mass := by
  intro F₀ F_impl f_sec init₀ J p' a' hf s' i
  right
  have hterm : ∀ w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p' ⟨0, NeZero.pos _⟩,
      total F_impl (coordTape init₀ P.jointPasses a' (sliceWord p' ⟨0, NeZero.pos _⟩ i w))
        (P.jointPasses p' s' i) ≤
      ϵ * ((n_kit : ℝ) * J.mass) := fun w => by
    have h := P.coordTape_step_total_le r_kit hC_nn hz η H_f ℓ_f hN hH hℓ ht₀
      a₀ b₀ hRp_nn hAq_nn hR_s hR_a hAq hf s' (sliceWord p' ⟨0, NeZero.pos _⟩ i w)
    rw [sliceWord_self] at h
    exact h.trans (mul_le_mul_of_nonneg_right hϵ_quote (by
      have hJ : 0 ≤ J.mass := by dsimp only [J]; rw [partsJ_mass]; positivity
      positivity))
  calc (∑ w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p' ⟨0, NeZero.pos _⟩,
        total F_impl (coordTape init₀ P.jointPasses a' (sliceWord p' ⟨0, NeZero.pos _⟩ i w))
          (P.jointPasses p' s' i))
      ≤ ∑ _w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p' ⟨0, NeZero.pos _⟩,
          ϵ * ((n_kit : ℝ) * J.mass) :=
        Finset.sum_le_sum fun w _ => hterm w
    _ = ϵ * Calibration.pageScale (m := fun _ : Fin G => r₄Card J_sym n_coord)
          p' ⟨0, NeZero.pos _⟩ n_kit J.mass := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        unfold Calibration.pageScale
        ring

theorem initTape_leaves_ub {E : Type} [Field E] [NumberField E]
    [IsGalois ℚ E]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X_m Z₀ d₀ n_kit d_kit G r₄ : ℕ} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X_m) Z₀ n_kit d_kit C_kit ε_kit)
    (hz : Z₀ + 1 = 2 ^ d₀) (η : ℝ)
    (hN : Narrow η (maxDepth (Bool × Erdos137.Relative.Cell X_m) Z₀ d₀))
    (t_top : ℝ) (a₀ b₀ : (Fin G → Fin r₄) → ℕ) (q : Fin G → Fin r₄)
    {v' : FinPlace E} {κ : ℝ} (M_m : ScaledModel v' κ) {h_top : ℝ} (hh : 0 ≤ h_top) :
    let f_sec := partsLeafSectors X_m Z₀ d₀ η hz hN
    let J := partsJ X_m Z₀ d₀ η hz hN
    let u := multiLeafInitTape r_kit f_sec t_top a₀ b₀ q
    (u.leaves M_m h_top).UB ⊥
      (Asymptotic.const M_m.U
        (h_top * (J.mass * r_kit.ctx.logSize (poolKit_fullExtent r_kit (a₀ q) (b₀ q))))) := by
  intro f_sec J u
  have _ := multiLeafInput_finite r_kit (a₀ q) (b₀ q)
  have _ := multiLeafInput_nonempty r_kit (a₀ q) (b₀ q)
  have hub := multiLeaf_var_leaf_entropy_ub r_kit (fun _ => f_sec)
    (fun _ l => (partsLeafSectors_mass X_m Z₀ d₀ η hz hN l).trans (partsJ_mass X_m Z₀ d₀ η hz hN).symm)
    a₀ b₀ q M_m hh
  refine hub.mono ?_ le_rfl
  change (Finset.univ.sup fun (p : Parts X_m Z₀ × Fin n_kit) =>
    Read.tap (Cone.up h_top) (fun _ (x : MultiLeafInput r_kit (a₀ q) (b₀ q)) =>
      multiLeafRaw r_kit (a₀ q) (b₀ q) PUnit.unit p.1 x p.2)) ≤
    varLeaves r_kit f_sec (a₀ q) (b₀ q) M_m h_top
  refine Finset.sup_le fun ⟨l, i_k⟩ _ => Read.le_iff.mpr fun W_w z hz_w => ?_
  unfold varLeaves at hz_w
  have hlat : W_w.At (Cone.up h_top) (fun i w => z i w l) :=
    (World.sees_tap.mp ((World.sees_finset_sup.mp hz_w).2 l (Finset.mem_univ l))).2
  exact World.sees_tap.mpr ⟨hz_w.assigns,
    hlat.map (fun _ sym => r_kit.signal l (a₀ q) (b₀ q) sym i_k)⟩

set_option maxHeartbeats 1800000 in
theorem GridPassEnv.globalPackets_endpoints_of_multiLeaf
    [Nonempty (Parts X Z₀)] [Profiles] [NeZero n_kit]
    (P : GridPassEnv B) {Λ : Type} [Fintype Λ] [Nonempty Λ]
    {α β : Type} (C_menu : Menu E α β (Fin m₁) G (r₄Card J_sym n_coord))
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {d₀ d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r_kit : Pool.Kit T_kit v_kit (Bool × Erdos137.Relative.Cell X) Z₀ n_kit d_kit C_kit ε_kit)
    (hC_nn : 0 ≤ C_kit)
    (hz : Z₀ + 1 = 2 ^ d₀) (η H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Erdos137.Relative.Cell X) Z₀ d₀)) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f)
    (a₀ b₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → ℕ)
    (k : Λ → ℕ) (top base0 ε ρ_allow : ℝ) (W_sys : WindowPrice.System E)
    (a : History G (Fin m₁))
    (htop : 0 ≤ top) (ht_top : top ≤ B.t_top) (hH_top : top ≤ H_f) (hk : ∀ l, 0 < k l)
    {R_p A_q_max : ℝ} (hRp_nn : 0 ≤ R_p) (hAq_nn : 0 ≤ A_q_max)
    (hR_s : ∀ s : Fin (Fintype.card J_sym + 1), Real.log ((B.p (some s)).val : ℝ) ≤ R_p)
    (hR_a : ∀ (y : Parts X Z₀) (g : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym))
      (i : Fin ((B.a_yg y g).n j)), Real.log (((B.a_yg y g).p j i).val : ℝ) ≤ R_p)
    (hAq : ∀ q, Pool.amount v_kit T_kit n_kit
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * d_kit)
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * a₀ q)
      (Pool.denom (Bool × Erdos137.Relative.Cell X) Z₀ * b₀ q) ≤ A_q_max)
    (hρ_allow :
      let J := partsJ X Z₀ d₀ η hz hN
      let b_std := RingOfIntegers.basis E
      let C_b := (exists_basis_arch_const b_std).choose
      let B_arch := basisSumSup E
      let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
      let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
      let M_init := W_mat + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1)
      let M_inc := Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
        2 * (W_δ + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1))
      let W_tape := Real.log (max 1 (C_b * (max 1 C_kit +
        (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch))) +
        (G : ℝ) * (R_p + meshMaxVol A) + A_q_max +
        (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p)
      let W_q := (Fintype.card (Parts X Z₀) : ℝ) * (W_tape + M_init + M_inc + 3 * ℓ_f)
      ((Fintype.card (Parts X Z₀) : ℝ) * levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
        (2 * W_q + 48) * Real.exp (-ℓ_f / 4) / J.mass) ≤ ρ_allow)
    (hl_base : ρ_allow ≤ base0 + ε)
    (hw_top :
      let J := partsJ X Z₀ d₀ η hz hN
      top * (∑ q : Fin G → Fin (r₄Card J_sym n_coord),
          J.mass * r_kit.ctx.logSize (poolKit_fullExtent r_kit (a₀ q) (b₀ q))) ≤
        (top * C_menu.slope 1 + (base0 + ε - ρ_allow)) *
          Joint.scale G (r₄Card J_sym n_coord) n_kit J.mass) :
    let F₀ := constFactory E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
    let F_impl := multiLeafFactory r_kit F₀
    let f_sec := partsLeafSectors X Z₀ d₀ η hz hN
    let init₀ := multiLeafInitTape r_kit f_sec B.t_top a₀ b₀
    let hs₀ : ∀ (q_u : PUnit.{1}) (l : Parts X Z₀) (i : Fin n_kit),
        f_sec (pairProj (Parts X Z₀) n_kit q_u l i).1 = f_sec l := fun _ _ _ => rfl
    let J := partsJ X Z₀ d₀ η hz hN
    let P_fn := globalPackets init₀ P.jointPasses (fun _ => F_impl) hs₀
      (fun _ => Cut.full J) (fun _ => le_rfl) k top J.mass base0 a
    ∀ l, Packets.error W_sys P_fn l (C_menu.slope (k l)) 0 ≤ ε ∧
      Packets.error W_sys P_fn l (C_menu.slope (k l)) top ≤ ε := by
  intro F₀ F_impl f_sec init₀ hs₀ J P_fn
  have hJ_pos : 0 < J.mass := by dsimp only [J]; rw [partsJ_mass]; have := hN.pos; positivity
  have hm_top : ∀ q i, top ≤ (coordTape init₀ P.jointPasses a q).top i := fun q i =>
    coordTape_top_ge (init₀ q) (multiLeafInitTape_empty r_kit f_sec B.t_top a₀ b₀ q)
      (coordSeq P.jointPasses a q) ht_top i
  have hu_lvl : top ≤ levelTop H_f 0 := by simpa [levelTop] using hH_top
  have hE : ∀ q (M_m : ScaledModel W_sys.v₀ 0),
      ((coordTape init₀ P.jointPasses a q).leaves M_m top).UB ⊥
        (Asymptotic.const M_m.U
          (top * (J.mass * r_kit.ctx.logSize (poolKit_fullExtent r_kit (a₀ q) (b₀ q)) +
            (coordTape init₀ P.jointPasses a q).length))) := fun q M_m =>
    coordTape_paid_leaves_ub init₀ P.jointPasses a q
      (multiLeafInitTape_empty r_kit f_sec B.t_top a₀ b₀ q) M_m htop
      (initTape_leaves_ub r_kit hz η hN B.t_top a₀ b₀ q M_m htop)
  have herr : (∑ q : Fin G → Fin (r₄Card J_sym n_coord),
      (coordTape init₀ P.jointPasses a q).allowance F_impl (pairProj (Parts X Z₀) n_kit)) ≤
      ρ_allow * Joint.scale G (r₄Card J_sym n_coord) n_kit J.mass := by
    have hall : ∀ q : Fin G → Fin (r₄Card J_sym n_coord),
        (coordTape init₀ P.jointPasses a q).allowance F_impl (pairProj (Parts X Z₀) n_kit) ≤
        ρ_allow * ((n_kit : ℝ) * J.mass) := fun q => by
      have h1 := P.coordTape_allowance_le r_kit hC_nn hz η H_f ℓ_f hN hH hℓ a₀ b₀
        hRp_nn hAq_nn hR_s hR_a hAq a q
      have h2 :
          (let J := partsJ X Z₀ d₀ η hz hN
          let b_std := RingOfIntegers.basis E
          let C_b := (exists_basis_arch_const b_std).choose
          let B_arch := basisSumSup E
          let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
          let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
          let M_init := W_mat + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1)
          let M_inc := Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) + Shadow.multCost b_std +
            2 * (W_δ + Shadow.multCost b_std + Real.log ((n_kit : ℝ) + 1))
          let W_tape := Real.log (max 1 (C_b * (max 1 C_kit +
            (G : ℝ) * ((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * B_arch))) +
            (G : ℝ) * (R_p + meshMaxVol A) + A_q_max +
            (((fillerCount A B.a_yg + 1 : ℕ) : ℝ) * (R_p + max 0 C_alloc) + R_p)
          let W_q := (Fintype.card (Parts X Z₀) : ℝ) * (W_tape + M_init + M_inc + 3 * ℓ_f)
          ((Fintype.card (Parts X Z₀) : ℝ) * levelTop H_f (Fintype.card (Parts X Z₀)) *
            (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
            (2 * W_q + 48) * Real.exp (-ℓ_f / 4))) ≤
          ρ_allow * J.mass := by
        dsimp only
        rwa [← div_le_iff₀ hJ_pos]
      calc (coordTape init₀ P.jointPasses a q).allowance F_impl (pairProj (Parts X Z₀) n_kit)
          ≤ (n_kit : ℝ) * (ρ_allow * J.mass) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        _ = ρ_allow * ((n_kit : ℝ) * J.mass) := by ring
    calc (∑ q, (coordTape init₀ P.jointPasses a q).allowance F_impl (pairProj (Parts X Z₀) n_kit))
        ≤ ∑ _q : Fin G → Fin (r₄Card J_sym n_coord), ρ_allow * ((n_kit : ℝ) * J.mass) :=
          Finset.sum_le_sum fun q _ => hall q
      _ = ρ_allow * Joint.scale G (r₄Card J_sym n_coord) n_kit J.mass := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          unfold Joint.scale
          ring
  exact globalPackets_endpoints C_menu init₀ P.jointPasses (fun _ => F_impl) hs₀
    (fun _ => Cut.full J) (fun _ => le_rfl) k top J.mass base0 ε W_sys a rfl hJ_pos htop hk
    hm_top hu_lvl (fun q => J.mass * r_kit.ctx.logSize (poolKit_fullExtent r_kit (a₀ q) (b₀ q)))
    hE herr hl_base hw_top

end JointStepAndEndpoints

section LowerStepAndSelect

open Erdos137.Calibration
attribute [local instance] Erdos137.Calibration.pageFintype

variable {K Q' ι₀ P Z R : Type} [Field K] [NumberField K]
  [IsGalois ℚ K] [Profiles] [Fintype Q'] [Nonempty Q'] [Fintype ι₀] [Fintype Z]
  {S₀ : ι₀ → Sector} {t_top e H₀ h_t H_low : ℝ} {b d : ℕ} [NeZero b]
  {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
  {I : P → Fin b → Sector} {T : Finset P} {J : Sector}

set_option maxHeartbeats 2400000 in
theorem slice_append_net_le_lower [Fintype R]
    (u : Q' → Tape K ι₀ S₀ t_top) (a : Pass K ι₀ p₀ t_top)
    (F₀ : Q' → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (B : WindowPrice.System K) (r : R → Query K (Q' → Shadow.Vec K b) J)
    (ht₀ : 0 ≤ t_top)
    (hHlow_nn : 0 ≤ H_low) (hHlow_le : H_low ≤ H₀)
    (hu : h_t ≤ levelTop H_low d)
    (hv : ∀ l ∈ T, ∀ k, weight l = 1 / (2 : ℝ) ^ k → levelTop H_low k ≤ t_top)
    (hm : ∀ j, (r j).m = 0 ∨ ¬ a.v.resPrime.val ∣ (r j).m)
    (hr : ∀ j, (r j).t ≤ h_t) :
    (slicePage u F₀ hs₀).net B r ≤
      (slicePage (fun w => Output.append (u w) a) F₀ hs₀).net B r + ∑ w : Q', bill (u w) a (F₀ w) := by
  let ι_sl := Q' × ι₀
  let ix_sl : ι_sl → Type := fun j => a.ix j.2
  let s_sl : ∀ j, Step a.v (ix_sl j) := fun j => a.s j.2
  let S_sl : ι_sl → Sector := fun j => S₀ j.2
  let X_sl := ∀ w : Q', (u w).X
  let A_sl : Env X_sl := Env.pi fun w => (u w).A
  let f_sl : ι_sl → X_sl → 𝓞 K := fun j x => (u j.1).f j.2 (x j.1)
  have hf_sl : ∀ j, A_sl.Typed (S_sl j) (f_sl j) := fun j _ _ he => (u j.1).typed j.2 (he j.1)
  let C_sl : Alphabet.Tiles s_sl a.κ t_top :=
    { e := a.tiles.e
      f := a.tiles.f
      n := fun j => a.tiles.n j.2
      B := fun j => a.tiles.B j.2
      cover := fun j => a.tiles.cover j.2
      low := fun j => a.tiles.low j.2 }
  let U_sl := Σ w : Q', (u w).U
  let j_sl : U_sl → ι_sl := fun z => ⟨z.1, (u z.1).key z.2⟩
  let g_sl : U_sl → Gal(K/ℚ) := fun z => (u z.1).act z.2
  let bands_sl : U_sl → Band := fun z => (u z.1).bands z.2
  let top_sl : U_sl → ℝ := fun z => (u z.1).top z.2
  let p_sl : Q' → P → Fin b → ι_sl := fun w l i => (w, p₀ PUnit.unit l i)
  let e_L := piCurryEquiv (fun (_ : Q') (j : ι₀) => (a.s j).Digit)
  let iso_L : (Alphabet.alphabet s_sl S_sl).IsIso
      (Env.pi fun _ : Q' => Alphabet.alphabet a.s S₀) e_L :=
    isIso_piCurry (fun _ j => Env.atom (S₀ j) (a.s j).Digit)
  let e_after : (∀ w : Q', (Output.append (u w) a).X) ≃ X_sl × Alphabet.Letters s_sl :=
    (piProdEquiv (fun w => (u w).X) (fun _ => Alphabet.Letters a.s)).trans
      ((Equiv.refl X_sl).prodCongr e_L.symm)
  have iso_after : (Env.pi fun w => (Output.append (u w) a).A).IsIso
      (A_sl.prod (Alphabet.alphabet s_sl S_sl)) e_after :=
    (isIso_prodPi (fun w => (u w).A) (fun _ => Alphabet.alphabet a.s S₀)).symm.trans
      (isIso_prod (isIso_refl A_sl) iso_L.symm)
  let F_sl_raw := sliceFleet u F₀ hs₀
  let G_sl_raw := fleetRelabelProj (sliceFleet (fun w => Output.append (u w) a) F₀ hs₀) e_after.symm iso_after.symm
  let F_sl : Fleet A_sl (Alphabet.before f_sl p_sl) e (fun _ => H_low) weight I d T J univ :=
    Carry.lowerFleet F_sl_raw (fun _ _ => hHlow_nn) (fun _ _ => hHlow_le)
  let G_sl : Fleet (A_sl.prod (Alphabet.alphabet s_sl S_sl)) (Alphabet.after s_sl f_sl p_sl)
      e (fun _ => H_low) weight I d T J univ :=
    Carry.lowerFleet G_sl_raw (fun _ _ => hHlow_nn) (fun _ _ => hHlow_le)
  have htw : Twins F_sl G_sl (fun w => (F₀ w).D PUnit.unit) h_t :=
    { old := fleetPi_robust _ (fun w => detTapeFleet_pullable (u w) (F₀ w) hs₀)
      fresh := robustRelabelProj
                 (fleetPi_robust _ (fun w => detTapeFleet_pullable (Output.append (u w) a) (F₀ w) hs₀))
                 e_after.symm iso_after.symm
      v₁ := Carry.lower_verified
              (fleetPi_verified _ (fun w => detTapeFleet_pullable (u w) (F₀ w) hs₀)
                (fun w => (F₀ w).D PUnit.unit)
                (fun w => detTapeFleet_verified (u w) (F₀ w) hs₀))
              (fun _ _ => hHlow_nn) (fun _ _ => hHlow_le)
      v₂ := Carry.lower_verified
              (verifiedRelabelProj
                (fleetPi_verified _ (fun w => detTapeFleet_pullable (Output.append (u w) a) (F₀ w) hs₀)
                  (fun w => (F₀ w).D PUnit.unit)
                  (fun w => detTapeFleet_verified (Output.append (u w) a) (F₀ w) hs₀))
                e_after.symm iso_after.symm)
              (fun _ _ => hHlow_nn) (fun _ _ => hHlow_le)
      typed₁ := fun q l i => (Alphabet.typedBefore S₀ (u q).f (u q).typed
                  (fun _ => p₀ PUnit.unit) (fun _ => hs₀ PUnit.unit) PUnit.unit l i).comp
                  (localPi (fun w => (u w).A) q)
      typed₂ := fun q l i t₁ t₂ h => by
                  change Alphabet.before (Output.append (u q) a).f (fun _ => p₀ PUnit.unit)
                      PUnit.unit l (t₁.1 q, fun j => t₁.2 (q, j)) i =
                    Alphabet.before (Output.append (u q) a).f (fun _ => p₀ PUnit.unit)
                      PUnit.unit l (t₂.1 q, fun j => t₂.2 (q, j)) i
                  exact Alphabet.typedBefore S₀ (Output.append (u q) a).f (Output.append (u q) a).typed
                    (fun _ => p₀ PUnit.unit) (fun _ => hs₀ PUnit.unit) PUnit.unit l i
                    ⟨h.1 q, fun j hj => h.2 (q, j) hj⟩
      pos := fun _ => hHlow_nn
      high := fun _ => hu }
  let tr_L := Alphabet.tracks s_sl S_sl f_sl hf_sl j_sl g_sl bands_sl top_sl
  let tr_R := Alphabet.tracks s_sl S_sl (Alphabet.enlarge s_sl f_sl)
    (Alphabet.typed s_sl S_sl f_sl hf_sl) (Alphabet.index s_sl C_sl j_sl)
    (Alphabet.action s_sl C_sl g_sl) (Alphabet.intervals s_sl C_sl bands_sl)
    (Alphabet.heights s_sl C_sl top_sl)
  have hl_low : ∀ z : U_sl, top_sl z ≤ t_top := fun z => (u z.1).low z.2
  have hv_tr : ∀ l ∈ T, ∀ k, weight l = 1 / (2 : ℝ) ^ k → ∀ _ : Q', levelTop H_low k ≤ t_top :=
    fun l hl k hw _ => hv l hl k hw
  have hj := Alphabet.transition s_sl S_sl f_sl hf_sl C_sl j_sl g_sl bands_sl top_sl p_sl
    a.m r F_sl G_sl s_sl B (fun w => (F₀ w).D PUnit.unit) a.pos a.unit ht₀ htw
    (fun _ l i => a.common PUnit.unit l i) hl_low hv_tr hm hr
    (fun j i => Output.gap a j.2 i) (fun j i => by unfold Output.gap; linarith)
  have hj_net := hj.level (Jets.lower K (Jets.prisms K))
  let P_L := page F_sl (Track.archive tr_L) (Alphabet.capacity S_sl j_sl bands_sl top_sl)
  let P_R := page G_sl (Track.archive tr_R)
    (Alphabet.capacity S_sl (Alphabet.index s_sl C_sl j_sl)
      (Alphabet.intervals s_sl C_sl bands_sl) (Alphabet.heights s_sl C_sl top_sl))
  have htr_L : Track.archive tr_L = testPi fun w => (u w).marks := by
    unfold Track.archive testPi
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    change (∑ i : (u w).U, (tr_L ⟨w, i⟩).old) = ((u w).marks).pull (localPi (fun j => (u j).A) w)
    rw [Tape.marks, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Track.old, Prior.mark, Test.win, Test.pull_run, Cmd.pull, Win.pull]
    rfl
  have hL_read : ∀ {v₀ : FinPlace K} {κ₀ : ℝ} (L₀ : ScaledModel v₀ κ₀),
      (P_L.marker + outputs r P_L.typed).read L₀ =
        ((slicePage u F₀ hs₀).marker + outputs r (slicePage u F₀ hs₀).typed).read L₀ := by
    intro v₀ κ₀ L₀
    change ((Track.archive tr_L).pull F_sl.work.loc + F_sl.work.aux + outputs r (vector_typed F_sl)).read L₀ =
      (((testPi fun w => (u w).marks).pull (sliceFleet u F₀ hs₀).work.loc +
        (sliceFleet u F₀ hs₀).work.aux) + outputs r (vector_typed (sliceFleet u F₀ hs₀))).read L₀
    rw [htr_L]
    rfl
  have hL_base : P_L.base = (slicePage u F₀ hs₀).base := by
    change F_sl.work.base + ∑ b : U_sl, _ = _ + ∑ w : Q', ∑ i : (u w).U, _
    rw [Fintype.sum_sigma]
    rfl
  have hL_eq : (slicePage u F₀ hs₀).net B r = P_L.net B r := by
    unfold Page.net
    rw [hL_base]
    exact congrArg (· - _) (B.C_transfer.cost_congr fun L₀ => (hL_read L₀).symm)
  have htr_R : (Track.archive tr_R).pull iso_after.local =
      testPi fun w => (Output.append (u w) a).marks := by
    let mkMark : ∀ (w : Q') (i : (Output.append (u w) a).U),
        Test K (Output.append (u w) a).A := fun w i =>
      Prior.mark
        (((Output.append (u w) a).typed ((Output.append (u w) a).key i)).post
          (fun y => (Output.append (u w) a).act i • y))
        ((Output.append (u w) a).bands i) ((Output.append (u w) a).top i)
    have h_inl : ∀ w (i : (u w).U),
        (tr_R (.inl ⟨w, i⟩)).old.pull iso_after.local =
          (mkMark w (.inl i)).pull (localPi (fun j => (Output.append (u j) a).A) w) := by
      intro w i
      simp only [mkMark, Track.old, Prior.mark, Test.win, Test.pull_run, Cmd.pull, Win.pull]
      rfl
    have h_inr : ∀ w (b : Σ j : ι₀, Σ i : a.ix j, Fin (a.tiles.n j i)),
        (tr_R (.inr ⟨⟨w, b.1⟩, b.2.1, b.2.2⟩)).old.pull iso_after.local =
          (mkMark w (.inr b)).pull (localPi (fun j => (Output.append (u j) a).A) w) := by
      intro w b
      simp only [mkMark, Track.old, Prior.mark, Test.win, Test.pull_run, Cmd.pull, Win.pull]
      rfl
    have h_split : ∀ w : Q',
        ((Output.append (u w) a).marks).pull (localPi (fun j => (Output.append (u j) a).A) w) =
          (∑ i : (u w).U, (tr_R (.inl ⟨w, i⟩)).old.pull iso_after.local) +
            ∑ b : Σ j : ι₀, Σ i : a.ix j, Fin (a.tiles.n j i),
              (tr_R (.inr ⟨⟨w, b.1⟩, b.2.1, b.2.2⟩)).old.pull iso_after.local := by
      intro w
      rw [Tape.marks, map_sum]
      have h_fint : (∑ i : (Output.append (u w) a).U,
            (mkMark w i).pull (localPi (fun j => (Output.append (u j) a).A) w)) =
          (∑ i : (u w).U, (mkMark w (.inl i)).pull (localPi (fun j => (Output.append (u j) a).A) w)) +
          ∑ b : Σ j : ι₀, Σ i : a.ix j, Fin (a.tiles.n j i),
            (mkMark w (.inr b)).pull (localPi (fun j => (Output.append (u j) a).A) w) := by
        change (∑ i : (u w).U ⊕ (Σ j : ι₀, Σ i : a.ix j, Fin (a.tiles.n j i)),
          (mkMark w i).pull (localPi (fun j => (Output.append (u j) a).A) w)) = _
        convert Fintype.sum_sum_type _
      refine h_fint.trans (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => (h_inl w i).symm)
        (Finset.sum_congr rfl fun b _ => (h_inr w b).symm))
    unfold Track.archive testPi
    rw [map_sum, Fintype.sum_sum_type, Fintype.sum_sigma]
    have h_inr_sigma :
        (∑ x : (Σ j : Q' × ι₀, Σ i : a.ix j.2, Fin (a.tiles.n j.2 i)),
            (tr_R (.inr x)).old.pull iso_after.local) =
          ∑ w : Q', ∑ b : Σ j : ι₀, Σ i : a.ix j, Fin (a.tiles.n j i),
            (tr_R (.inr ⟨⟨w, b.1⟩, b.2.1, b.2.2⟩)).old.pull iso_after.local := by
      rw [Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fintype.sum_sigma]
    rw [h_inr_sigma, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => (h_split w).symm
  have hR_read : ∀ {v₀ : FinPlace K} {κ₀ : ℝ} (L₀ : ScaledModel v₀ κ₀),
      (P_R.marker + outputs r P_R.typed).read L₀ =
        ((slicePage (fun w => Output.append (u w) a) F₀ hs₀).marker +
          outputs r (slicePage (fun w => Output.append (u w) a) F₀ hs₀).typed).read L₀ := by
    intro v₀ κ₀ L₀
    let G₀ := sliceFleet (fun w => Output.append (u w) a) F₀ hs₀
    have hR_pull : (Track.archive tr_R).pull G_sl.work.loc =
        ((Track.archive tr_R).pull iso_after.local).pull G₀.work.loc :=
      (test_pull_pull iso_after.local G₀.work.loc _).symm.trans (test_pull_congr _ _ rfl _)
    change ((Track.archive tr_R).pull G_sl.work.loc + G_sl.work.aux + outputs r (vector_typed G_sl)).read L₀ =
      (((testPi fun w => (Output.append (u w) a).marks).pull G₀.work.loc + G₀.work.aux) +
        outputs r (vector_typed G₀)).read L₀
    rw [hR_pull, htr_R]
    rfl
  have hR_base : P_R.base = (slicePage (fun w => Output.append (u w) a) F₀ hs₀).base := by
    change G_sl.work.base + Alphabet.capacity S_sl (Alphabet.index s_sl C_sl j_sl)
        (Alphabet.intervals s_sl C_sl bands_sl) (Alphabet.heights s_sl C_sl top_sl) =
      (sliceFleet (fun w => Output.append (u w) a) F₀ hs₀).work.base +
        ∑ w : Q', ∑ i : (Output.append (u w) a).U, _
    congr 1
    rw [Alphabet.capacity, Fintype.sum_sum_type, Fintype.sum_sigma]
    have h2 : ∑ b : Σ j : ι_sl, Σ i : ix_sl j, Fin (C_sl.n j i),
          (S_sl b.1).mass * t_top * (C_sl.B b.1 b.2.1 b.2.2).len =
        ∑ w : Q', ∑ b : Σ j : ι₀, Σ i : a.ix j, Fin (a.tiles.n j i),
          (S₀ b.1).mass * t_top * (a.tiles.B b.1 b.2.1 b.2.2).len := by
      rw [Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fintype.sum_sigma]
    have hsum : ∑ w : Q', ∑ i : (Output.append (u w) a).U,
          (S₀ ((Output.append (u w) a).key i)).mass * (Output.append (u w) a).top i *
            ((Output.append (u w) a).bands i).len =
        (∑ w : Q', ∑ i : (u w).U,
          (S₀ ((u w).key i)).mass * (u w).top i * ((u w).bands i).len) +
        ∑ w : Q', ∑ b : Σ j : ι₀, Σ i : a.ix j, Fin (a.tiles.n j i),
          (S₀ b.1).mass * t_top * (a.tiles.B b.1 b.2.1 b.2.2).len := by
      have hw : ∀ w : Q', ∑ i : (Output.append (u w) a).U,
            (S₀ ((Output.append (u w) a).key i)).mass * (Output.append (u w) a).top i *
              ((Output.append (u w) a).bands i).len =
          (∑ i : (u w).U, (S₀ ((u w).key i)).mass * (u w).top i * ((u w).bands i).len) +
          ∑ b : Σ j : ι₀, Σ i : a.ix j, Fin (a.tiles.n j i),
            (S₀ b.1).mass * t_top * (a.tiles.B b.1 b.2.1 b.2.2).len := by
        intro w
        let eU : (Output.append (u w) a).U ≃
            ((u w).U ⊕ (Σ j : ι₀, Σ i : a.ix j, Fin (a.tiles.n j i))) :=
          Equiv.refl _
        refine (Fintype.sum_equiv eU
            (fun i => (S₀ ((Output.append (u w) a).key i)).mass * (Output.append (u w) a).top i *
              ((Output.append (u w) a).bands i).len)
            (fun i => (S₀ (Sum.elim (u w).key (fun b => b.1) i)).mass *
              Sum.elim (u w).top (fun _ => t_top) i *
              (Sum.elim (u w).bands (fun b => a.tiles.B b.1 b.2.1 b.2.2) i).len)
            fun _ => rfl).trans ?_
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
      simp_rw [hw]
      exact Finset.sum_add_distrib
    dsimp only [Alphabet.index, Alphabet.heights, Alphabet.intervals, Sum.elim]
    rw [h2, ← hsum]
  have hR_eq : P_R.net B r = (slicePage (fun w => Output.append (u w) a) F₀ hs₀).net B r := by
    unfold Page.net
    rw [hR_base]
    exact congrArg (· - _) (B.C_transfer.cost_congr fun L₀ => hR_read L₀)
  have herr_sum : F_sl.work.err ≤ ∑ w : Q', (F₀ w).allowance (Alphabet.before (u w).f p₀) := by
    change (∑ w : Q', (detTapeFleet (u w) (F₀ w) hs₀).work.err) ≤ _
    exact Finset.sum_le_sum fun w _ => detTapeFleet_err_le (u w) (F₀ w) hs₀
  have hsur_eq : Track.surcharge tr_L a.v a.κ = ∑ w : Q', Output.surcharge (u w) a := by
    unfold Track.surcharge Output.surcharge
    rw [Fintype.sum_sigma]
    rfl
  have hfee_eq : (Track.archive tr_L).fee =
      ∑ w : Q', (Track.archive (Alphabet.tracks a.s S₀ (u w).f (u w).typed
        (u w).key (u w).act (u w).bands (u w).top)).fee := by
    unfold Track.archive
    rw [map_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Track.old, Prior.mark, Test.fee_run, WindowPrice.Cmd.fee, Win.rms, Win.marker]
    have hE : ∀ σ : K →+* ℂ,
        (letI := Fintype.ofFinite X_sl
         𝔼 x : X_sl, ‖σ ((((u w).act i • (u w).f ((u w).key i) (x w) : 𝓞 K) : K) /
           ((1 : 𝓞 K) : K))‖ ^ 2) =
        (letI := Fintype.ofFinite (u w).X
         𝔼 x : (u w).X, ‖σ ((((u w).act i • (u w).f ((u w).key i) x : 𝓞 K) : K) /
           ((1 : 𝓞 K) : K))‖ ^ 2) :=
      fun σ => expect_pi_coord_finite (X := fun w' => (u w').X) w
        (fun y => ‖σ ((((u w).act i • (u w).f ((u w).key i) y : 𝓞 K) : K) /
          ((1 : 𝓞 K) : K))‖ ^ 2)
    refine congrArg (fun E => (Cut.full (S₀ ((u w).key i))).I.mass * ((u w).bands i).width *
        (psi (((u w).bands i).lo / ((u w).bands i).hi) +
          Real.log ((if (Cut.full (S₀ ((u w).key i))).J = (Cut.full (S₀ ((u w).key i))).I
              then (1 : ℝ) else 3) +
            Real.exp (2 * (0 : ℝ)) * E) / 2)) ?_
    exact Finset.expect_congr rfl fun σ _ => hE σ
  have hold_eq : a.κ * ((Track.archive tr_L).fee / a.v.place.weight) =
      ∑ w : Q', oldFee (u w) a := by
    unfold oldFee
    rw [hfee_eq, Finset.sum_div, Finset.mul_sum]
  have hspill_eq : ∑ j : ι_sl, ∑ i : ix_sl j, (S_sl j).mass * t_top * Output.gap a j.2 i =
      ∑ w : Q', spill (S := S₀) a := by
    unfold spill
    rw [Fintype.sum_prod_type]
  have hcost_le :
      F_sl.work.err + Track.surcharge tr_L a.v a.κ +
        a.κ * ((Track.archive tr_L).fee / a.v.place.weight) +
        ∑ j : ι_sl, ∑ i : ix_sl j, (S_sl j).mass * t_top * Output.gap a j.2 i ≤
      ∑ w : Q', Output.bill (u w) a (F₀ w) := by
    rw [hsur_eq, hold_eq, hspill_eq]
    simp only [Output.bill, Finset.sum_add_distrib]
    exact add_le_add (add_le_add (add_le_add herr_sum le_rfl) le_rfl) le_rfl
  rw [hL_eq, ← hR_eq]
  exact hj_net.trans (add_le_add le_rfl hcost_le)

set_option maxHeartbeats 1200000 in
theorem slice_play_net_le_lower [Fintype R]
    (u : Q' → Tape K ι₀ S₀ t_top) (ds : List (Pass K ι₀ p₀ t_top))
    (F₀ : Q' → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (B : WindowPrice.System K) (r : R → Query K (Q' → Shadow.Vec K b) J)
    (ht₀ : 0 ≤ t_top)
    (hHlow_nn : 0 ≤ H_low) (hHlow_le : H_low ≤ H₀)
    (hu : h_t ≤ levelTop H_low d)
    (hv : ∀ l ∈ T, ∀ k, weight l = 1 / (2 : ℝ) ^ k → levelTop H_low k ≤ t_top)
    (hm : ∀ j, legal ds (r j).m)
    (hr : ∀ j, (r j).t ≤ h_t) :
    (slicePage u F₀ hs₀).net B r ≤
      (slicePage (fun w => play (u w) ds) F₀ hs₀).net B r + ∑ w : Q', Output.total (F₀ w) (u w) ds := by
  induction ds generalizing u with
  | nil =>
    simp [play, Output.total]
  | cons a ds ih =>
    have hm1 : ∀ j, (r j).m = 0 ∨ ¬ a.v.resPrime.val ∣ (r j).m :=
      fun j => (legal_cons.mp (hm j)).1
    have hm2 : ∀ j, legal ds (r j).m :=
      fun j => (legal_cons.mp (hm j)).2
    have h1 := slice_append_net_le_lower u a F₀ hs₀ B r ht₀ hHlow_nn hHlow_le hu hv hm1 hr
    have h2 := ih (fun w => Output.append (u w) a) hm2
    have hsum : (∑ w : Q', bill (u w) a (F₀ w) + ∑ w : Q', Output.total (F₀ w) (Output.append (u w) a) ds) =
        ∑ w : Q', Output.total (F₀ w) (u w) (a :: ds) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Output.total]
    rw [← hsum]
    calc
      (slicePage u F₀ hs₀).net B r
          ≤ (slicePage (fun w => Output.append (u w) a) F₀ hs₀).net B r + ∑ w : Q', bill (u w) a (F₀ w) := h1
      _   ≤ ((slicePage (fun w => play (Output.append (u w) a) ds) F₀ hs₀).net B r +
              ∑ w : Q', Output.total (F₀ w) (Output.append (u w) a) ds) + ∑ w : Q', bill (u w) a (F₀ w) :=
            add_le_add h2 le_rfl
      _   = (slicePage (fun w => play (u w) (a :: ds)) F₀ hs₀).net B r +
              (∑ w : Q', bill (u w) a (F₀ w) + ∑ w : Q', Output.total (F₀ w) (Output.append (u w) a) ds) := by
            simp only [play, List.foldl_cons]; ring

end LowerStepAndSelect

section LowerGlobalSelect

open Erdos137.Calibration
attribute [local instance] Erdos137.Calibration.pageFintype

variable {K Λ σ ι₀ P Z : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles]
  {G n b : ℕ} [hn : NeZero n] [NeZero b] [Fintype Λ] [Nonempty Λ]
  [Fintype ι₀] [Fintype Z]
  {S₀ : ι₀ → Sector} {t_top e H₀ : ℝ} {p₀ : PUnit.{1} → P → Fin b → ι₀}
  {weight : P → ℝ} {I : P → Fin b → Sector}
  {d : ℕ} {T : Finset P} {J : Sector}

private def sliceModQueryLower {G n b : ℕ} (p : Fin G) (t₀ : Fin n)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J) (k : ℕ) (top : ℝ)
    (_i : Fin n) (a : Fin b × OtherWords (m := fun _ : Fin G => n) p t₀) :
    Query K (OtherWords (m := fun _ : Fin G => n) p t₀ → Shadow.Vec K b) J where
  g := {
    toFun := fun v => v a.2 a.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  cut := c a.1
  narrow := (hc a.1).trans (c a.1).le
  t := top
  m := k

omit [Fintype Λ] [Nonempty Λ] in
set_option maxHeartbeats 2400000 in
theorem globalPackets_slice_step_le_lower
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (W : WindowPrice.System K)
    (ht₀ : 0 ≤ t_top) (hω : 0 < ω)
    (h_t H_low : ℝ) (hht : top ≤ h_t)
    (hHlow_nn : 0 ≤ H_low) (hHlow_le : H_low ≤ H₀)
    (hu : h_t ≤ levelTop H_low d)
    (hv : ∀ l ∈ T, ∀ k', weight l = 1 / (2 : ℝ) ^ k' → levelTop H_low k' ≤ t_top)
    {p : Fin G} {a : History G σ} (hf : Filled p.val a) (s : σ) (l : Λ)
    (M : Fin G → Factor K n) (hp_unit : M p = 1)
    (d_fn : (Fin G → Fin n) → ℝ) (hd_le : ∀ q, d_fn q ≤ h_t)
    (hcop : ∀ i l', passes p s i = [] ∨ legal (passes p s i) (k l'))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ i, passes p s i = [] ∨
      ∑ w : OtherWords (m := fun _ : Fin G => n) p ⟨0, NeZero.pos n⟩,
        total (F₀ (sliceWord p ⟨0, NeZero.pos n⟩ i w))
          (coordTape init₀ passes a (sliceWord p ⟨0, NeZero.pos n⟩ i w)) (passes p s i) ≤
      ρ * pageScale (m := fun _ : Fin G => n) p ⟨0, NeZero.pos n⟩ b ω) :
    let P_a := globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a
    let P_b := globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 (Function.update a p (some s))
    Calibration.measured (m := fun _ : Fin G => n) M P_a.c P_a.Φ P_a.typed (P_a.T l) W P_a.ω (P_a.base l) d_fn - ρ ≤
    Calibration.measured (m := fun _ : Fin G => n) M P_b.c P_b.Φ P_b.typed (P_b.T l) W P_b.ω (P_b.base l) d_fn := by
  let t₀ : Fin n := ⟨0, NeZero.pos n⟩
  let u_sl : History G σ → Fin n → OtherWords (m := fun _ : Fin G => n) p t₀ → Tape K ι₀ S₀ t_top :=
    fun hist i w => coordTape init₀ passes hist (sliceWord p t₀ i w)
  let F_sl : Fin n → OtherWords (m := fun _ : Fin G => n) p t₀ →
      Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J :=
    fun i w => F₀ (sliceWord p t₀ i w)
  let U_sl : History G σ → Fin n → Page K (OtherWords (m := fun _ : Fin G => n) p t₀) b J :=
    fun hist i => slicePage (u_sl hist i) (F_sl i) hs₀
  let r_mod : Λ → Fin n → (Fin b × OtherWords (m := fun _ : Fin G => n) p t₀) →
      Query K (OtherWords (m := fun _ : Fin G => n) p t₀ → Shadow.Vec K b) J :=
    fun l' i q' => sliceModQueryLower p t₀ c hc (k l') top i q'
  let a' := Function.update a p (some s)
  let credit : Λ → ℝ := fun l' => base0 + top * Packets.prefixRate K (k l')
  have mk_group : ∀ hist, Nonempty (Grouping (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 hist)
      (grouped p t₀ c hc r_mod (U_sl hist) ω credit)) := by
    intro hist
    let A_hist := (globalFleet init₀ passes F₀ hs₀ hist).work.env
    let B_hist := Env.pi fun i => (sliceFleet (u_sl hist i) (F_sl i) hs₀).work.env
    let e_sl : (globalPage init₀ passes F₀ hs₀ hist).Ω ≃ (∀ i, (U_sl hist i).Ω) :=
      (Equiv.piCongrLeft' (fun q => (detTapeFleet (coordTape init₀ passes hist q) (F₀ q) hs₀).work.Y)
        (sliceWordEquiv p t₀)).trans (sigmaCurryEquiv _)
    have iso_sl : A_hist.IsIso B_hist e_sl := by
      intro J' x y
      constructor
      · intro h i w
        exact h (sliceWord p t₀ i w)
      · intro h q
        have hq := h (q p) ⟨Function.update q p t₀, Function.update_self ..⟩
        have heq_q : sliceWord p t₀ (q p) ⟨Function.update q p t₀, Function.update_self ..⟩ = q := by
          ext r
          rcases eq_or_ne r p with rfl | hr
          · simp [sliceWord]
          · simp [sliceWord, hr]
        have hpt : ∀ (i : Fin n) (w : OtherWords (m := fun _ : Fin G => n) p t₀)
            (q' : Fin G → Fin n), q' = sliceWord p t₀ i w →
            (detTapeFleet (u_sl hist i w) (F_sl i w) hs₀).work.env.rel J' (e_sl x i w) (e_sl y i w) →
            (detTapeFleet (coordTape init₀ passes hist q') (F₀ q') hs₀).work.env.rel J' (x q') (y q') := by
          intro i w q' hq' h_iw
          change (detTapeFleet (coordTape init₀ passes hist (sliceWord p t₀ i w))
              (F₀ (sliceWord p t₀ i w)) hs₀).work.env.rel J'
            (x (sliceWord p t₀ i w)) (y (sliceWord p t₀ i w)) at h_iw
          subst hq'
          exact h_iw
        exact hpt (q p) ⟨Function.update q p t₀, Function.update_self ..⟩ q heq_q.symm hq
    let iso_loc : A_hist.Local B_hist e_sl := iso_sl.local
    refine ⟨{
      e := e_sl
      iso := iso_sl
      coords := by
        intro u j x
        change datum (m := fun _ : Fin G => n) (form (globalPage init₀ passes F₀ hs₀ hist) u) j x =
          datum (m := fun _ : Fin G => n)
            (Calibration.letters (m := fun _ : Fin G => n) p t₀
              (Calibration.values (m := fun _ : Fin G => n) p t₀ (U_sl hist)) u) j (e_sl x)
        rw [Joint.single (globalPage init₀ passes F₀ hs₀ hist) u j x]
        rw [Calibration.letters_single (m := fun _ : Fin G => n) p t₀
          (Calibration.values (m := fun _ : Fin G => n) p t₀ (U_sl hist)) u j (e_sl x)]
        have hf_eq : forgetWord (m := fun _ : Fin G => n) p t₀ j =
            ⟨Function.update j p t₀, Function.update_self ..⟩ := by
          ext r
          rcases eq_or_ne r p with rfl | hr
          · simp [forgetWord]
          · simp [forgetWord, hr]
        rw [hf_eq]
        have heq_q : sliceWord p t₀ (j p) ⟨Function.update j p t₀, Function.update_self ..⟩ = j := by
          ext r
          rcases eq_or_ne r p with rfl | hr
          · simp [sliceWord]
          · simp [sliceWord, hr]
        have hval_pt : ∀ (i : Fin n) (w : OtherWords (m := fun _ : Fin G => n) p t₀)
            (q : Fin G → Fin n), q = sliceWord p t₀ i w →
            (globalPage init₀ passes F₀ hs₀ hist).value x q u =
              Calibration.values (m := fun _ : Fin G => n) p t₀ (U_sl hist) i u w (e_sl x i) := by
          intro i w q hq
          subst hq
          rfl
        exact hval_pt (j p) ⟨Function.update j p t₀, Function.update_self ..⟩ j heq_q.symm
      cut := rfl
      mass := rfl
      price := by
        ext l'
        change (globalPage init₀ passes F₀ hs₀ hist).base / Joint.scale G n b ω + credit l' =
          𝔼 i : Fin n, ((U_sl hist i).base / pageScale (m := fun _ : Fin G => n) p t₀ b ω + credit l')
        have hsum_q : (globalPage init₀ passes F₀ hs₀ hist).base =
            ∑ i : Fin n, (U_sl hist i).base := by
          change (∑ q, (detTapeFleet (coordTape init₀ passes hist q) (F₀ q) hs₀).work.base) +
              (∑ q, Alphabet.capacity S₀ (coordTape init₀ passes hist q).key
                (coordTape init₀ passes hist q).bands (coordTape init₀ passes hist q).top) =
            ∑ i : Fin n, ((∑ w, (detTapeFleet (u_sl hist i w) (F_sl i w) hs₀).work.base) +
              (∑ w, Alphabet.capacity S₀ (u_sl hist i w).key (u_sl hist i w).bands (u_sl hist i w).top))
          simp only [← Finset.sum_add_distrib]
          refine (Fintype.sum_equiv (sliceWordEquiv p t₀) _
            (fun x : (Σ i : Fin n, OtherWords (m := fun _ : Fin G => n) p t₀) =>
              (detTapeFleet (u_sl hist x.1 x.2) (F_sl x.1 x.2) hs₀).work.base +
                Alphabet.capacity S₀ (u_sl hist x.1 x.2).key
                  (u_sl hist x.1 x.2).bands (u_sl hist x.1 x.2).top) fun q => ?_).trans
            (Fintype.sum_sigma _)
          have heq_q : sliceWord p t₀ (q p) ⟨Function.update q p t₀, Function.update_self ..⟩ = q := by
            ext r
            rcases eq_or_ne r p with rfl | hr
            · simp [sliceWord]
            · simp [sliceWord, hr]
          have hpt : ∀ (i : Fin n) (w : OtherWords (m := fun _ : Fin G => n) p t₀)
              (q' : Fin G → Fin n), q' = sliceWord p t₀ i w →
              (detTapeFleet (coordTape init₀ passes hist q') (F₀ q') hs₀).work.base +
                Alphabet.capacity S₀ (coordTape init₀ passes hist q').key
                  (coordTape init₀ passes hist q').bands (coordTape init₀ passes hist q').top =
              (detTapeFleet (u_sl hist i w) (F_sl i w) hs₀).work.base +
                Alphabet.capacity S₀ (u_sl hist i w).key (u_sl hist i w).bands (u_sl hist i w).top := by
            intro i w q' hq'; subst hq'; rfl
          exact hpt (q p) ⟨Function.update q p t₀, Function.update_self ..⟩ q heq_q.symm
        have hcard_nat : Fintype.card (Fin G → Fin n) =
            n * Fintype.card (OtherWords (m := fun _ : Fin G => n) p t₀) := by
          rw [Fintype.card_congr (sliceWordEquiv p t₀), Fintype.card_sigma]
          simp [Finset.sum_const, Fintype.card_fin]
        have hcard_q : (Fintype.card (Fin G → Fin n) : ℝ) =
            (n : ℝ) * (Fintype.card (OtherWords (m := fun _ : Fin G => n) p t₀) : ℝ) := by
          exact_mod_cast hcard_nat
        have hscale_eq : Joint.scale G n b ω =
            (n : ℝ) * pageScale (m := fun _ : Fin G => n) p t₀ b ω := by
          unfold Joint.scale pageScale
          rw [hcard_q]
          ring
        have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        have hpne : pageScale (m := fun _ : Fin G => n) p t₀ b ω ≠ 0 := by
          unfold pageScale
          have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
          have hc' : (0 : ℝ) < Fintype.card (OtherWords (m := fun _ : Fin G => n) p t₀) :=
            Nat.cast_pos.mpr Fintype.card_pos
          positivity
        rw [hsum_q, hscale_eq, Finset.expect_add_distrib, Finset.expect_const (Finset.univ_nonempty),
            Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← Finset.sum_div]
        field_simp [hne, hpne]
      prior := by
        intro l'
        change ((testPi fun q => (coordTape init₀ passes hist q).marks).pull
              (globalFleet init₀ passes F₀ hs₀ hist).work.loc +
            testPi (fun q => (detTapeFleet (coordTape init₀ passes hist q) (F₀ q) hs₀).work.aux)) +
            outputs (modrow c hc (k l') top) (vector_typed (globalFleet init₀ passes F₀ hs₀ hist)) =
          (∑ i : Fin n, (((testPi fun w => (u_sl hist i w).marks).pull
              (sliceFleet (u_sl hist i) (F_sl i) hs₀).work.loc +
              (sliceFleet (u_sl hist i) (F_sl i) hs₀).work.aux) +
            outputs (r_mod l' i) (vector_typed (sliceFleet (u_sl hist i) (F_sl i) hs₀))).pull
              (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc
        have hr_sum :
            (∑ i : Fin n, (((testPi fun w => (u_sl hist i w).marks).pull
                (sliceFleet (u_sl hist i) (F_sl i) hs₀).work.loc +
                (sliceFleet (u_sl hist i) (F_sl i) hs₀).work.aux) +
              outputs (r_mod l' i) (vector_typed (sliceFleet (u_sl hist i) (F_sl i) hs₀))).pull
                (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc =
            (∑ i : Fin n, (((testPi fun w => (u_sl hist i w).marks).pull
                (sliceFleet (u_sl hist i) (F_sl i) hs₀).work.loc).pull
                (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc) +
            (∑ i : Fin n, (((sliceFleet (u_sl hist i) (F_sl i) hs₀).work.aux).pull
                (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc) +
            (∑ i : Fin n, ((outputs (r_mod l' i) (vector_typed (sliceFleet (u_sl hist i) (F_sl i) hs₀))).pull
                (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc) := by
          simp only [map_sum, map_add, Finset.sum_add_distrib]
        have h1 : (testPi fun q => (coordTape init₀ passes hist q).marks).pull
              (globalFleet init₀ passes F₀ hs₀ hist).work.loc =
            ∑ i : Fin n, (((testPi fun w => (u_sl hist i w).marks).pull
                (sliceFleet (u_sl hist i) (F_sl i) hs₀).work.loc).pull
                (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc := by
          have h1_l : (testPi fun q => (coordTape init₀ passes hist q).marks).pull
                (globalFleet init₀ passes F₀ hs₀ hist).work.loc =
              ∑ q : Fin G → Fin n, ((coordTape init₀ passes hist q).marks).pull
                ((localPi (fun q' => (coordTape init₀ passes hist q').A) q).comp
                  (globalFleet init₀ passes F₀ hs₀ hist).work.loc) := by
            unfold testPi
            rw [map_sum]
            exact Finset.sum_congr rfl fun q _ => test_pull_pull _ _ _
          have h1_r : (∑ i : Fin n, (((testPi fun w => (u_sl hist i w).marks).pull
                  (sliceFleet (u_sl hist i) (F_sl i) hs₀).work.loc).pull
                  (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc) =
              ∑ x : (Σ i : Fin n, OtherWords (m := fun _ : Fin G => n) p t₀),
                ((u_sl hist x.1 x.2).marks).pull
                  (((localPi (fun w' => (u_sl hist x.1 w').A) x.2).comp
                    (sliceFleet (u_sl hist x.1) (F_sl x.1) hs₀).work.loc).comp
                    ((localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) x.1).comp iso_loc)) := by
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun i _ => ?_
            erw [test_pull_pull]
            unfold testPi
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            exact (test_pull_pull _ _ _).trans (test_pull_pull _ _ _)
          rw [h1_l, h1_r]
          refine Fintype.sum_equiv (sliceWordEquiv p t₀) _ _ fun q => ?_
          have heq_q : sliceWord p t₀ (q p) ⟨Function.update q p t₀, Function.update_self ..⟩ = q := by
            ext r
            rcases eq_or_ne r p with rfl | hr
            · simp [sliceWord]
            · simp [sliceWord, hr]
          have hpt : ∀ (i : Fin n) (w : OtherWords (m := fun _ : Fin G => n) p t₀)
              (q' : Fin G → Fin n), q' = sliceWord p t₀ i w →
              ((coordTape init₀ passes hist q').marks).pull
                  ((localPi (fun q'' => (coordTape init₀ passes hist q'').A) q').comp
                    (globalFleet init₀ passes F₀ hs₀ hist).work.loc) =
                ((u_sl hist i w).marks).pull
                  (((localPi (fun w' => (u_sl hist i w').A) w).comp
                    (sliceFleet (u_sl hist i) (F_sl i) hs₀).work.loc).comp
                    ((localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i).comp iso_loc)) := by
            intro i w q' hq'
            subst hq'
            exact test_pull_congr _ _ rfl _
          exact hpt (q p) ⟨Function.update q p t₀, Function.update_self ..⟩ q heq_q.symm
        have h2 : testPi (fun q => (detTapeFleet (coordTape init₀ passes hist q) (F₀ q) hs₀).work.aux) =
            ∑ i : Fin n, (((sliceFleet (u_sl hist i) (F_sl i) hs₀).work.aux).pull
              (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc := by
          have h2_r : (∑ i : Fin n, (((sliceFleet (u_sl hist i) (F_sl i) hs₀).work.aux).pull
                  (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc) =
              ∑ x : (Σ i : Fin n, OtherWords (m := fun _ : Fin G => n) p t₀),
                ((detTapeFleet (u_sl hist x.1 x.2) (F_sl x.1 x.2) hs₀).work.aux).pull
                  ((localPi (fun w' => (detTapeFleet (u_sl hist x.1 w') (F_sl x.1 w') hs₀).work.env) x.2).comp
                    ((localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) x.1).comp iso_loc)) := by
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun i _ => ?_
            erw [test_pull_pull]
            change ((∑ w, ((detTapeFleet (u_sl hist i w) (F_sl i w) hs₀).work.aux).pull
                (localPi (fun w' => (detTapeFleet (u_sl hist i w') (F_sl i w') hs₀).work.env) w)).pull
                ((localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i).comp iso_loc)) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            exact test_pull_pull _ _ _
          rw [h2_r]
          unfold testPi
          refine Fintype.sum_equiv (sliceWordEquiv p t₀) _ _ fun q => ?_
          have heq_q : sliceWord p t₀ (q p) ⟨Function.update q p t₀, Function.update_self ..⟩ = q := by
            ext r
            rcases eq_or_ne r p with rfl | hr
            · simp [sliceWord]
            · simp [sliceWord, hr]
          have hpt : ∀ (i : Fin n) (w : OtherWords (m := fun _ : Fin G => n) p t₀)
              (q' : Fin G → Fin n), q' = sliceWord p t₀ i w →
              ((detTapeFleet (coordTape init₀ passes hist q') (F₀ q') hs₀).work.aux).pull
                  (localPi (fun q'' => (detTapeFleet (coordTape init₀ passes hist q'') (F₀ q'') hs₀).work.env) q') =
                ((detTapeFleet (u_sl hist i w) (F_sl i w) hs₀).work.aux).pull
                  ((localPi (fun w' => (detTapeFleet (u_sl hist i w') (F_sl i w') hs₀).work.env) w).comp
                    ((localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i).comp iso_loc)) := by
            intro i w q' hq'
            subst hq'
            exact test_pull_congr _ _ rfl _
          exact hpt (q p) ⟨Function.update q p t₀, Function.update_self ..⟩ q heq_q.symm
        have h3 : outputs (modrow c hc (k l') top) (vector_typed (globalFleet init₀ passes F₀ hs₀ hist)) =
            ∑ i : Fin n, ((outputs (r_mod l' i) (vector_typed (sliceFleet (u_sl hist i) (F_sl i) hs₀))).pull
              (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc := by
          have h3_l : outputs (modrow c hc (k l') top) (vector_typed (globalFleet init₀ passes F₀ hs₀ hist)) =
              ∑ u_b : Fin b, ∑ q : Fin G → Fin n,
                Test.run (.tap ⟨c u_b,
                  fun x => (globalPage init₀ passes F₀ hs₀ hist).value x q u_b,
                  fun _ _ hxy => congrFun (congrFun
                    (((vector_typed (globalFleet init₀ passes F₀ hs₀ hist)).mono ((hc u_b).trans (c u_b).le)) hxy) q) u_b,
                  k l'⟩) top := by
            simp only [outputs, Fintype.sum_prod_type]
            rfl
          have h3_r :
              (∑ i : Fin n, ((outputs (r_mod l' i) (vector_typed (sliceFleet (u_sl hist i) (F_sl i) hs₀))).pull
                (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc) =
              ∑ u_b : Fin b, ∑ x : (Σ i : Fin n, OtherWords (m := fun _ : Fin G => n) p t₀),
                Test.run (.tap ⟨c u_b,
                  fun x_1 => (U_sl hist x.1).value (e_sl x_1 x.1) x.2 u_b,
                  fun _ _ hxy => congrFun (congrFun
                    ((((vector_typed (sliceFleet (u_sl hist x.1) (F_sl x.1) hs₀)).mono ((hc u_b).trans (c u_b).le)).comp
                      ((localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) x.1).comp iso_loc)) hxy) x.2) u_b,
                  k l'⟩) top := by
            have hpull : ∀ i : Fin n,
                ((outputs (r_mod l' i) (vector_typed (sliceFleet (u_sl hist i) (F_sl i) hs₀))).pull
                  (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc =
                (outputs (r_mod l' i) (vector_typed (sliceFleet (u_sl hist i) (F_sl i) hs₀))).pull
                  ((localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i).comp iso_loc) :=
              fun i => test_pull_pull _ _ _
            simp_rw [hpull, outputs, Fintype.sum_prod_type, map_sum, Test.pull_run, Cmd.pull, Tap.pull]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u_b _ => ?_
            rw [Fintype.sum_sigma]
            rfl
          rw [h3_l, h3_r]
          refine Finset.sum_congr rfl fun u_b _ => Fintype.sum_equiv (sliceWordEquiv p t₀) _ _ fun q => ?_
          refine congrArg (fun z => Test.run (.tap z) top) (Tap.ext rfl (funext fun x => ?_) rfl)
          have heq_q : sliceWord p t₀ (q p) ⟨Function.update q p t₀, Function.update_self ..⟩ = q := by
            ext r
            rcases eq_or_ne r p with rfl | hr
            · simp [sliceWord]
            · simp [sliceWord, hr]
          have hpt : ∀ (i : Fin n) (w : OtherWords (m := fun _ : Fin G => n) p t₀)
              (q' : Fin G → Fin n), q' = sliceWord p t₀ i w →
              (globalPage init₀ passes F₀ hs₀ hist).value x q' u_b =
                (U_sl hist i).value (e_sl x i) w u_b := by
            intro i w q' hq'
            subst hq'
            rfl
          exact hpt (q p) ⟨Function.update q p t₀, Function.update_self ..⟩ q heq_q.symm
        rw [hr_sum, h1, h2, h3] }⟩
  have hga := (mk_group a).some
  have hgb := (mk_group a').some
  dsimp only
  rw [hga.cost M W l d_fn, hgb.cost M W l d_fn]
  have hps : 0 < pageScale (m := fun _ : Fin G => n) p t₀ b ω := by
    unfold pageScale
    have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
    have hc' : (0 : ℝ) < Fintype.card (OtherWords (m := fun _ : Fin G => n) p t₀) :=
      Nat.cast_pos.mpr Fintype.card_pos
    positivity
  refine pagePay_level_net (m := fun _ : Fin G => n) p t₀ M hp_unit c hc (r_mod l)
    (U_sl a) (U_sl a') W d_fn ω (credit l) ρ hps fun i => ?_
  rcases hcop i l with h_nil | h_leg
  · have hu_eq : u_sl a' i = u_sl a i := funext fun w => by
      dsimp only [u_sl, a']
      rw [coordTape_update init₀ passes hf s, sliceWord_self, h_nil]
      rfl
    have hU_eq : U_sl a' i = U_sl a i := by
      dsimp only [U_sl]; rw [hu_eq]
    rw [hU_eq]
    exact le_add_of_nonneg_right (mul_nonneg hρ hps.le)
  · have hu_eq : u_sl a' i = fun w => play (u_sl a i w) (passes p s i) := funext fun w => by
      dsimp only [u_sl, a']
      rw [coordTape_update init₀ passes hf s, sliceWord_self]
    have hU_eq : U_sl a' i = slicePage (fun w => play (u_sl a i w) (passes p s i)) (F_sl i) hs₀ := by
      dsimp only [U_sl]; rw [hu_eq]
    rw [hU_eq]
    have hm_wp : ∀ j : (Fin b × OtherWords (m := fun _ : Fin G => n) p t₀) ⊕
        (Fin b × OtherWords (m := fun _ : Fin G => n) p t₀),
        legal (passes p s i) ((withPrefix p t₀ M c hc (r_mod l) d_fn i j).m) := by
      rintro (j | j)
      · exact h_leg
      · exact Or.inl rfl
    have hr_wp : ∀ j : (Fin b × OtherWords (m := fun _ : Fin G => n) p t₀) ⊕
        (Fin b × OtherWords (m := fun _ : Fin G => n) p t₀),
        (withPrefix p t₀ M c hc (r_mod l) d_fn i j).t ≤ h_t := by
      rintro (j | j)
      · exact hht
      · exact hd_le _
    rcases hstep i with h_nil2 | h_cost
    · have hu_eq2 : u_sl a' i = u_sl a i := funext fun w => by
        dsimp only [u_sl, a']
        rw [coordTape_update init₀ passes hf s, sliceWord_self, h_nil2]
        rfl
      have hU_eq2 : U_sl a' i = U_sl a i := by
        dsimp only [U_sl]; rw [hu_eq2]
      rw [← hU_eq, hU_eq2]
      exact le_add_of_nonneg_right (mul_nonneg hρ hps.le)
    · exact (slice_play_net_le_lower (u_sl a i) (passes p s i) (F_sl i) hs₀ W _ ht₀
        hHlow_nn hHlow_le hu hv hm_wp hr_wp).trans (add_le_add le_rfl h_cost)

omit [Fintype Λ] [Nonempty Λ] in
theorem globalPackets_comparison_lower
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (W : WindowPrice.System K)
    {B H D ρ H_low : ℝ}
    (ht₀ : 0 ≤ t_top) (htop : D + (G : ℝ) * H ≤ top) (hω : 0 < ω)
    (hHlow_nn : 0 ≤ H_low) (hHlow_le : H_low ≤ H₀)
    (hu : top ≤ levelTop H_low d)
    (hv : ∀ l ∈ T, ∀ k', weight l = 1 / (2 : ℝ) ^ k' → levelTop H_low k' ≤ t_top)
    (hcop : ∀ p s i l', passes p s i = [] ∨ legal (passes p s i) (k l'))
    (hρ : 0 ≤ ρ)
    (hstep : ∀ p a, Filled p.val a → ∀ s i, passes p s i = [] ∨
      ∑ w : OtherWords (m := fun _ : Fin G => n) p ⟨0, NeZero.pos n⟩,
        total (F₀ (sliceWord p ⟨0, NeZero.pos n⟩ i w))
          (coordTape init₀ passes a (sliceWord p ⟨0, NeZero.pos n⟩ i w)) (passes p s i) ≤
      ρ * pageScale (m := fun _ : Fin G => n) p ⟨0, NeZero.pos n⟩ b ω) :
    Comparison (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0) W B H D ρ := by
  intro p x hx s l
  exact globalPackets_slice_step_le_lower init₀ passes F₀ hs₀ c hc k top ω base0 W
    ht₀ hω top H_low le_rfl hHlow_nn hHlow_le hu hv hx.used s l x.mat (hx.fresh p le_rfl).1
    (Calibration.depth D x.step) (fun q => (hx.depth_le D q).trans htop)
    (hcop p s) hρ (hstep p x.history hx.used s)

omit [Fintype Λ] [Nonempty Λ] in
theorem globalPackets_error_step_lower
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (W : WindowPrice.System K)
    {ρ H_low : ℝ}
    (ht₀ : 0 ≤ t_top) (hω : 0 < ω)
    (hHlow_nn : 0 ≤ H_low) (hHlow_le : H_low ≤ H₀)
    (hu : top ≤ levelTop H_low d)
    (hv : ∀ l ∈ T, ∀ k', weight l = 1 / (2 : ℝ) ^ k' → levelTop H_low k' ≤ t_top)
    (hcop : ∀ p s i l', passes p s i = [] ∨ legal (passes p s i) (k l'))
    (hρ : 0 ≤ ρ)
    (hstep : ∀ p a, Filled p.val a → ∀ s i, passes p s i = [] ∨
      ∑ w : OtherWords (m := fun _ : Fin G => n) p ⟨0, NeZero.pos n⟩,
        total (F₀ (sliceWord p ⟨0, NeZero.pos n⟩ i w))
          (coordTape init₀ passes a (sliceWord p ⟨0, NeZero.pos n⟩ i w)) (passes p s i) ≤
      ρ * pageScale (m := fun _ : Fin G => n) p ⟨0, NeZero.pos n⟩ b ω)
    (p : Fin G) (a : History G σ) (ha : Filled p.val a) (s : σ) (l : Λ) (rate : ℝ)
    {t : ℝ} (ht : t ≤ top) :
    Packets.error W (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a) l rate t - ρ ≤
      Packets.error W (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0
        (Function.update a p (some s))) l rate t := by
  rw [Packets.error_eq, Packets.error_eq, sub_right_comm]
  exact sub_le_sub (globalPackets_slice_step_le_lower init₀ passes F₀ hs₀ c hc k top ω base0 W
    ht₀ hω top H_low le_rfl hHlow_nn hHlow_le hu hv ha s l (fun _ => 1) rfl (fun _ => t) (fun _ => ht)
    (hcop p s) hρ (hstep p a ha s)) le_rfl

theorem globalPackets_select_shift_lower [Fintype σ] [Nonempty σ]
    {α β : Type} (C : Menu K α β σ G n)
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (W : WindowPrice.System K)
    {B H D cap Δ₀ η ε ζ ρ H_low : ℝ} {g : ℕ}
    (hΔ : 0 ≤ Δ₀)
    (s : SweepScale C k B top cap)
    (data : ∀ i ≤ G, ∀ a : History G σ, (∀ q, a q = none ↔ i ≤ q.val) →
      RawPacketShift C k (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0) s a Δ₀)
    (ht₀ : 0 ≤ t_top) (hω : 0 < ω) (hρ : 0 ≤ ρ) (hζ : 0 ≤ ζ)
    (hHlow_nn : 0 ≤ H_low) (hHlow_le : H_low ≤ H₀)
    (hu : top ≤ levelTop H_low d)
    (hv : ∀ l ∈ T, ∀ k', weight l = 1 / (2 : ℝ) ^ k' → levelTop H_low k' ≤ t_top)
    (hcop : ∀ p s' i l', passes p s' i = [] ∨ legal (passes p s' i) (k l'))
    (hstep : ∀ p a, Filled p.val a → ∀ s' i, passes p s' i = [] ∨
      ∑ w : OtherWords (m := fun _ : Fin G => n) p ⟨0, NeZero.pos n⟩,
        total (F₀ (sliceWord p ⟨0, NeZero.pos n⟩ i w))
          (coordTape init₀ passes a (sliceWord p ⟨0, NeZero.pos n⟩ i w)) (passes p s' i) ≤
      ρ * pageScale (m := fun _ : Fin G => n) p ⟨0, NeZero.pos n⟩ b ω)
    (initial : ∀ l, -ζ ≤ Packets.error W
      (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 (fun _ => none)) l (C.slope (k l)) (top / 2))
    (ends : ∀ i ≤ G, ∀ a : History G σ, Filled i a → ∀ l,
      Packets.error W (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a) l (C.slope (k l)) 0 ≤ ε ∧
      Packets.error W (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a) l (C.slope (k l)) top ≤ ε)
    (hH : 0 < H) (hg : 1 ≤ (g : ℝ)) (hG : G = g ^ 8)
    (hcap : (G : ℝ) * H ≤ cap) (hcap' : 2 * H * ((g : ℝ) ^ 2) ^ 3 ≤ cap)
    (hD : 2 * H * ((g : ℝ) ^ 2) ^ 3 ≤ D) (ht : D + G * H + 2 * H * ((g : ℝ) ^ 2) ^ 3 ≤ top)
    (hgap : 2 * remainder H ((g : ℝ) ^ 2) cap (overhead K + Δ₀) 0 (ε + 2 * (ζ + G * ρ)) < (G : ℝ) * η) :
    ∃ p : Fin G, ∃ x : State K σ G n, Valid B H p.val x ∧
      ∀ ξ Δ, Extension (child B H) State.step (C.rates k)
          (pay (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0) W) D p.val x ξ Δ →
        (𝔼 l, Δ l) ≤ (n : ℝ) * (η + ρ) + ξ := by
  let P_fn := globalPackets init₀ passes F₀ hs₀ c hc k top ω base0
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  have htop : 0 < top := lt_of_lt_of_le (by positivity) ht
  have hdtop : D + G * H ≤ top := (le_add_of_nonneg_right (by positivity)).trans ht
  have hmid_top : top / 2 ≤ top := by linarith only [htop]
  have hprop : ∀ l i, i ≤ G → ∀ a : History G σ, Filled i a →
      Packets.error W (P_fn (fun _ => none)) l (C.slope (k l)) (top / 2) - i * ρ ≤
        Packets.error W (P_fn a) l (C.slope (k l)) (top / 2) := by
    intro l i hi a ha
    induction i generalizing a with
    | zero =>
      have he : a = fun _ => none := funext fun q => (ha q).mpr (Nat.zero_le _)
      simp [he]
    | succ i ih =>
      let p : Fin G := ⟨i, hi⟩
      have hp : a p ≠ none := fun h => Nat.not_succ_le_self i ((ha p).mp h)
      obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists.mp hp
      let a' := Function.update a p none
      have hf : Filled i a' := by
        intro q
        by_cases h : q = p
        · subst q; simp [a', p]
        have hn : q.val ≠ i := fun hh => h (Fin.ext hh)
        unfold a'
        rw [Function.update_of_ne h, ha q]
        omega
      have he : Function.update a' p (some s') = a := by simp [a', ← hs']
      have hstep' := globalPackets_error_step_lower init₀ passes F₀ hs₀ c hc k top ω base0 W
        ht₀ hω hHlow_nn hHlow_le hu hv hcop hρ hstep p a' hf s' l (C.slope (k l)) hmid_top
      rw [he] at hstep'
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact (sub_le_sub (ih (by omega) a' hf) le_rfl).trans hstep'
  have hr_ov₀ : 0 ≤ overhead K :=
    Finset.sum_nonneg fun _ _ => add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hr_ov : 0 ≤ overhead K + Δ₀ := add_nonneg hr_ov₀ hΔ
  have hy : 1 ≤ (g : ℝ) ^ 2 := one_le_pow₀ hg
  have hcmp : Comparison P_fn W B H D ρ :=
    globalPackets_comparison_lower init₀ passes F₀ hs₀ c hc k top ω base0 W
      ht₀ hdtop hω hHlow_nn hHlow_le hu hv hcop hρ hstep
  have hpd : ∀ i ≤ G, ∀ a : History G σ, Filled i a →
      PacketDataShift C k P_fn W s a Δ₀ (ε + 2 * (ζ + G * ρ)) := by
    intro i hi a ha
    let u := data i hi a ha
    refine ⟨u, fun l x hx => ?_⟩
    have hh := hprop l i hi a ha
    refine reflected_bound htop (by positivity)
      (Packets.error_convex W (P_fn a) l (C.slope (k l)) top u.pos)
      (ends i hi a ha l).1 (ends i hi a ha l).2 ?_ hx
    linarith only [hh, initial l, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ G) hρ]
  obtain ⟨p, x, hx, _, he⟩ := selected P_fn W C k s.hB hH hg hG hcap hcap' hr_ov
    (fun i hi x hx l => sweep_bounds_shift C k P_fn W s hΔ hx (hpd i hi x.history hx.used) l hH hy hD ht)
    hcmp hgap
  exact ⟨p, x, hx, by simpa using he⟩

theorem polar_select_global_fill_shift_lower
    {E J_p σ : Type} [Field E] [NumberField E] [Fintype J_p] [DecidableEq J_p]
    [IsGalois ℚ E] {X Z M G : ℕ} [NeZero M] {ζ_p : E} {hζ_p : IsPrimitiveRoot ζ_p M} {t_p : ℝ}
    {V U : J_p → Actual E} {fee : J_p → ℝ} {D_p : ∀ i, LeafData hζ_p t_p X Z (V i) (fee i)}
    (A_arr : Arrangement hζ_p V U fee D_p) {n_p : ℕ}
    (e_p : Fin (Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)) ≃
      (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p))
    (D₀ : ℝ) (J₀ : Grid G σ t_p) {f₁ : ℕ}
    (shift_fill : Fin G × Fin f₁ → ℕ)
    (band_fill : Fin G × Fin f₁ → Band)
    (τ_fill : Fin G × Fin f₁ → Gal(E/ℚ))
    (hbound : ∀ x, band_fill x ≤ J₀.cover)
    (hsep : (Set.univ : Set (β_fill G σ f₁)).Pairwise fun k l =>
      Disjoint ((Sum.elim J₀.band band_fill k : Band) : Set ℝ)
        ((Sum.elim J₀.band band_fill l : Band) : Set ℝ))
    (r_menu : (E →+* ℂ) → ℝ) (hr_menu : ∀ τ, 0 < r_menu τ)
    {Y₁ Y₂ Λ ι₀ P_p Z_p : Type}
    [Fintype Y₁] [Fintype Y₂] [Nonempty Y₁] [Nonempty Y₂]
    [Fintype Λ] [Nonempty Λ]
    [Fintype σ] [Nonempty σ]
    [NeZero (Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
      Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p))]
    {b_out : ℕ} [NeZero b_out]
    [Fintype ι₀] [Fintype Z_p]
    {A₁ : Env Y₁} {A₂ : Env Y₂}
    {u₀ : Fin ((Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)) +
      (Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)))}
    {S₀ : ι₀ → Sector} {t_top e_t H₀ : ℝ} {p₀ : PUnit.{1} → P_p → Fin b_out → ι₀}
    {weight : P_p → ℝ} {I_sec : P_p → Fin b_out → Sector}
    {d_tr : ℕ} {T_tr : Finset P_p} {J_tr : Sector}
    (init₀ : (Fin G → Fin ((Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)) +
      (Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)))) → Tape E ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin ((Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)) +
      (Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p))) →
      List (Pass E ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin ((Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)) +
      (Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)))) →
      Factory E Z_p PUnit.{1} b_out e_t (fun _ => H₀) weight I_sec d_tr T_tr J_tr)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I_sec l i)
    (c : Fin b_out → Cut) (hc : ∀ u, J_tr ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (W : WindowPrice.System E)
    {B H D₁ cap Δ₀ η ε ζ ϵ δ a H_low : ℝ} {g : ℕ}
    (s : σ)
    (hΔ : 0 ≤ Δ₀)
    (m : SweepScale (markedFill A_arr e_p D₀ J₀ shift_fill band_fill τ_fill hbound hsep r_menu hr_menu) k B top cap)
    (data : ∀ i ≤ G, ∀ a' : History G σ, (∀ q, a' q = none ↔ i ≤ q.val) →
      RawPacketShift (markedFill A_arr e_p D₀ J₀ shift_fill band_fill τ_fill hbound hsep r_menu hr_menu)
        k (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0) m a' Δ₀)
    (ht₀ : 0 ≤ t_top) (hω : 0 < ω) (hϵ : 0 ≤ ϵ) (hζ : 0 ≤ ζ)
    (hHlow_nn : 0 ≤ H_low) (hHlow_le : H_low ≤ H₀)
    (hu : top ≤ levelTop H_low d_tr)
    (hv_lvl : ∀ l ∈ T_tr, ∀ k', weight l = 1 / (2 : ℝ) ^ k' → levelTop H_low k' ≤ t_top)
    (hcop : ∀ p' s' i l', passes p' s' i = [] ∨ legal (passes p' s' i) (k l'))
    (hstep : ∀ p' a', Filled p'.val a' → ∀ s' i, passes p' s' i = [] ∨
      ∑ w : OtherWords (m := fun _ : Fin G =>
          ((Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
            Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)) +
          (Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
            Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p))))
          p' ⟨0, NeZero.pos _⟩,
        total (F₀ (sliceWord p' ⟨0, NeZero.pos _⟩ i w))
          (coordTape init₀ passes a' (sliceWord p' ⟨0, NeZero.pos _⟩ i w)) (passes p' s' i) ≤
      ϵ * Calibration.pageScale (m := fun _ : Fin G =>
          ((Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
            Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)) +
          (Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
            Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p))))
          p' ⟨0, NeZero.pos _⟩ b_out ω)
    (initial : ∀ l, -ζ ≤ Packets.error W
      (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 (fun _ => none)) l
      ((markedFill A_arr e_p D₀ J₀ shift_fill band_fill τ_fill hbound hsep r_menu hr_menu).slope (k l))
      (top / 2))
    (ends : ∀ i ≤ G, ∀ a' : History G σ, Filled i a' → ∀ l,
      Packets.error W (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a') l
        ((markedFill A_arr e_p D₀ J₀ shift_fill band_fill τ_fill hbound hsep r_menu hr_menu).slope (k l)) 0 ≤ ε ∧
      Packets.error W (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a') l
        ((markedFill A_arr e_p D₀ J₀ shift_fill band_fill τ_fill hbound hsep r_menu hr_menu).slope (k l)) top ≤ ε)
    (hH_pos : 0 < H) (hg : 1 ≤ (g : ℝ)) (hG : G = g ^ 8)
    (hcap : (G : ℝ) * H ≤ cap) (hcap' : 2 * H * ((g : ℝ) ^ 2) ^ 3 ≤ cap)
    (hD_lvl : 2 * H * ((g : ℝ) ^ 2) ^ 3 ≤ D₁) (ht_top : D₁ + G * H + 2 * H * ((g : ℝ) ^ 2) ^ 3 ≤ top)
    (hgap : 2 * remainder H ((g : ℝ) ^ 2) cap (overhead E + Δ₀) 0 (ε + 2 * (ζ + G * ϵ)) < (G : ℝ) * η)
    (hδ : 0 < δ)
    (ha : Split.Wide E (Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
      Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)) δ a)
    (hB : Real.exp (3 * a ^ 3) ≤ B) (hlarge : Real.exp (a ^ 2) ≤ B)
    (hb : 0 < b_out)
    (hD₀ : |D₀| ≤ a ^ 2)
    (hbase : ∀ j, |(Erdos137.Price.packet hζ_p 1 t_p (V j)).B / (Module.finrank ℚ E : ℝ)| ≤ a ^ 2)
    (ρ : σ × Fin (Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
      Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)) → FinPlace E)
    (hq : ∀ i, ((ρ i).resPrime.val : ℝ) ∈ Set.Icc (Real.exp (a ^ 3)) (Real.exp (2 * a ^ 3)))
    (hv : (2 * B) ^ (3 ^ ((Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)) +
      (Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p))) *
      Module.finrank ℚ E) < m.v.resPrime.val)
    (hdisc : m.v.abv (discr E) = 1)
    (hshort : (markedFill A_arr e_p D₀ J₀ shift_fill band_fill τ_fill hbound hsep r_menu hr_menu).R.envelope.hi ≤
      m.v.resPrime.val *
        (markedFill A_arr e_p D₀ J₀ shift_fill band_fill τ_fill hbound hsep r_menu hr_menu).R.envelope.lo)
    (hor : ∀ j, Half.Orbit m.v ρ (k j)) (hk : ∀ j, (k j).Coprime m.v.resPrime.val)
    (hk₀ : ∀ j, 0 < k j)
    (hnoise : Half.noise m.v ρ
      (markedFill A_arr e_p D₀ J₀ shift_fill band_fill τ_fill hbound hsep r_menu hr_menu).N ≤ m.noise)
    (ξ : ℝ)
    (he : (Fintype.card σ : ℝ)⁻¹ * (H / 2) *
      ((Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) : ℕ) : ℝ) *
      (overhead E + Δ₀) ≤ ξ)
    (ht : ((Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) : ℕ) : ℝ) *
      (H * (Module.finrank ℚ E * δ)) ≤ ξ / 2)
    (hξ : 0 ≤ ξ)
    (hsmall : (((Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)) +
      (Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p) +
        Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)) : ℕ) : ℝ) *
      (η + ϵ) ≤ ξ / 2) :
    let Cf := markedFill A_arr e_p D₀ J₀ shift_fill band_fill τ_fill hbound hsep r_menu hr_menu
    let P_fn := globalPackets init₀ passes F₀ hs₀ c hc k top ω base0
    let rk_p := Fintype.card (GraphIndex J_p (Coordinates n_p J_p) ⊕ Coordinates n_p J_p)
    let b₀ := fun j => (Erdos137.Price.packet hζ_p 1 t_p (V j)).B / (Module.finrank ℚ E : ℝ)
    let sz := fun τ => jointSizes (baseSizes E (Coordinates n_p J_p) b₀ τ ∘ e_p) (Real.exp (-D₀))
    let q₀ := fun τ x => graphOrder (N := Coordinates n_p J_p) (fun j => A_arr.orders j τ x)
    ∃ (p : Fin G) (x : State E σ G ((rk_p + rk_p) + (rk_p + rk_p))), Valid B H p.val x ∧
      ∀ (R : ∀ i : σ, RawPacketShift Cf k P_fn m (x.basal p i).history Δ₀)
        (V₁ : ∀ i : σ, Erdos137.Calibration.Edge.Trial.BlocksShift p u₀ A₁ A₂ (R i)),
      (∀ i u d y, (V₁ i).blank u d y = (V₁ s).blank u d y) →
      (∀ i, (V₁ i).T = (V₁ s).T) →
      let F := fun i => (V₁ i).split hΔ
      let y := (F s).rightPay W x D₁
      let B₀ := fun l => ((rk_p + rk_p : ℕ) : ℝ) * Cf.offset p (k l)
      let u₁ := (Fintype.card σ : ℝ)⁻¹ * (H / 2)
      (∀ i l, |(F i).leftMid W x D₁ H l - (F i).leftPay W x D₁ l -
        (H / 2) * (B₀ l - rk_p * (Module.finrank ℚ E : ℝ) * D₀)| ≤ ξ / 2) →
      (∀ l, |y (H / 2 + u₁) l - y 0 l - (H / 2 + u₁) * B₀ l| ≤ ξ / 2) →
      (∀ l, |y H l - y 0 l - H * B₀ l| ≤ ξ) →
      ∃ i : σ, ∀ L : Factor E (rk_p + rk_p),
        IsUnit L ∧ (∀ (τ : E →ₐ[ℚ] ℂ) j l, ‖τ (L j l : E)‖ ≤ Real.exp (a ^ 2)) →
        ∀ h ∈ orderedBox (rk_p + rk_p) H,
        |(𝔼 l, mainBill h (rowRate L sz (Cf.offset p (k l))) (physicalJet A_arr.m q₀ (Fintype.card (Parts X Z)) e_p L)) -
          (𝔼 l, (F i).gain W x D₁ H L h l)| ≤ 2 * ((rk_p + rk_p : ℕ) + 2 : ℝ) * (6 * ξ) := by
  let Cf := markedFill A_arr e_p D₀ J₀ shift_fill band_fill τ_fill hbound hsep r_menu hr_menu
  let P_fn := globalPackets init₀ passes F₀ hs₀ c hc k top ω base0
  obtain ⟨p, x, hx, hExt⟩ := globalPackets_select_shift_lower Cf init₀ passes F₀ hs₀ c hc k top ω base0 W
    hΔ m data ht₀ hω hϵ hζ hHlow_nn hHlow_le hu hv_lvl hcop hstep initial ends hH_pos hg hG
    hcap hcap' hD_lvl ht_top hgap
  refine ⟨p, x, hx, fun R V₁ hblank_eq hT_eq => ?_⟩
  have hExt0 : ∀ Δ, Extension (child B H) State.step (Cf.rates k) (pay P_fn W) D₁ p.val x 0 Δ →
      (𝔼 l, Δ l) ≤ ξ / 2 := fun Δ hext => by
    have h0 := hExt 0 Δ hext
    rw [add_zero] at h0
    exact h0.trans hsmall
  have hD_nonneg : 0 ≤ D₁ := le_trans (by positivity) hD_lvl
  have htop_le : D₁ + G * H + H ≤ top := by
    have hg2 : H ≤ 2 * H * ((g : ℝ) ^ 2) ^ 3 := by
      have hg_sq : (1 : ℝ) ≤ (g : ℝ) ^ 2 := one_le_pow₀ hg
      have hg_cube : (1 : ℝ) ≤ ((g : ℝ) ^ 2) ^ 3 := one_le_pow₀ hg_sq
      have h1 : (1 : ℝ) ≤ 2 * ((g : ℝ) ^ 2) ^ 3 := by linarith
      nlinarith [hH_pos, h1]
    linarith only [ht_top, hg2]
  exact polar_select_fill_shift A_arr e_p D₀ J₀ shift_fill band_fill τ_fill hbound hsep r_menu hr_menu
    P_fn W k x D₁ m R V₁ s hΔ hδ ha hx hD_nonneg hH_pos.le hB hlarge hb
    (fun _ => hω) hD₀ hbase ρ hq hv hdisc hshort hor hk hk₀ htop_le hnoise
    (fun _ => rfl) hblank_eq hT_eq ξ he ht hξ hExt0

end LowerGlobalSelect

end OutputQuoteStepCostAndEndpoints

end
end Erdos137.FinalPlan

#print axioms Erdos137.FinalPlan.GridAllocBase.jointFactor_log_le
#print axioms Erdos137.FinalPlan.GridAllocBase.coordProd_abs_le
#print axioms Erdos137.FinalPlan.GridPassEnv.jointPasses_growth_le
#print axioms Erdos137.FinalPlan.GridPassEnv.coordTape_size_le
#print axioms Erdos137.FinalPlan.GridPassEnv.coordTape_allowance_le
#print axioms Erdos137.FinalPlan.GridPassEnv.coordTape_step_total_le
#print axioms Erdos137.FinalPlan.GridPassEnv.globalPackets_step_cost_le
#print axioms Erdos137.FinalPlan.initTape_leaves_ub
#print axioms Erdos137.FinalPlan.GridPassEnv.globalPackets_endpoints_of_multiLeaf
#print axioms Erdos137.FinalPlan.globalPackets_empty_lowerStart
#print axioms Erdos137.FinalPlan.slice_append_net_le_lower
#print axioms Erdos137.FinalPlan.slice_play_net_le_lower
#print axioms Erdos137.FinalPlan.globalPackets_slice_step_le_lower
#print axioms Erdos137.FinalPlan.globalPackets_comparison_lower
#print axioms Erdos137.FinalPlan.globalPackets_error_step_lower
#print axioms Erdos137.FinalPlan.globalPackets_select_shift_lower
#print axioms Erdos137.FinalPlan.polar_select_global_fill_shift_lower

