import UpFinalJointTape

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


/-! ## Section 3: Single-Coordinate Endpoints & General Sub-Slice `Varying` Variation -/

section SubSlice

private def singleModQuery {K : Type} [Field K] {b : ℕ} {J : Sector}
    (k : ℕ) (top : ℝ) (u : Fin b) : Query K (PUnit.{1} → Shadow.Vec K b) J where
  g := { toFun := fun v => v PUnit.unit u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  cut := Cut.full J
  narrow := le_rfl
  t := top
  m := k

theorem single_at_zero {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (W : WindowPrice.System K)
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)
    {top : ℝ} {m_val : ℕ} (htop : 0 ≤ top) (hm : ∀ i, 0 ≤ u.top i) (hm_pos : 0 < m_val) :
    W.C.cost (coordFullTest u F hs top m_val) ≤
      coordBase u F hs + u.allowance F p +
        (b : ℝ) * J.mass * (top * ((Module.finrank ℚ K : ℝ) * Real.log (m_val : ℝ))) := by
  have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  let q₀ : Fin 0 → Fin 1 := Fin.elim0
  let U₀ := slicePage (fun _ : Fin 0 → Fin 1 => u) (fun _ => F) hs
  have hiso : (detTapeFleet u F hs).work.env.IsIso U₀.env
      { toFun := fun y _ => y
        invFun := fun f => f q₀
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun q' => by rw [Subsingleton.elim q' q₀] } :=
    fun _ _ _ => ⟨fun h _ => h, fun h => h q₀⟩
  have hpull_eq : (U₀.marker + outputs (modrow (G := 0) (n := 1) (fun _ => Cut.full J) (fun _ => le_rfl) m_val top)
      U₀.typed).pull hiso.local = coordFullTest u F hs top m_val := by
    rw [map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · change ((testPi (fun _ : Fin 0 → Fin 1 => u.marks)).pull
          (sliceFleet (fun _ : Fin 0 → Fin 1 => u) (fun _ => F) hs).work.loc +
        (sliceFleet (fun _ : Fin 0 → Fin 1 => u) (fun _ => F) hs).work.aux).pull hiso.local =
        u.marks.pull (detTapeFleet u F hs).work.loc + (detTapeFleet u F hs).work.aux
      refine (map_add (Test.pull hiso.local) _ _).trans (congrArg₂ (fun x y => x + y) ?_ ?_)
      · simp only [testPi, Finset.univ_unique, Finset.sum_singleton]
        exact (test_pull_pull _ _ _).trans ((test_pull_pull _ _ _).trans (test_pull_congr _ _ rfl _))
      · change (testPi fun _ : Fin 0 → Fin 1 => (detTapeFleet u F hs).work.aux).pull hiso.local = _
        simp only [testPi, Finset.univ_unique, Finset.sum_singleton]
        exact (test_pull_pull _ _ _).trans (test_pull_id _ _)
    · simp only [coordModTest, outputs, modrow, Fintype.sum_prod_type, Finset.univ_unique,
        Finset.sum_singleton, map_sum, Test.tap, Test.pull_run, Cmd.pull, Tap.pull]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun z => Test.run (.tap z) top) (Tap.ext rfl rfl rfl)
  rw [← hpull_eq, W.C_transfer.cost_iso hiso]
  refine cold_ub W fun M => ?_
  have hp := prefix_cost (n := 1) (G := 0) U₀ M (fun _ => Cut.full J) (fun _ => le_rfl) hm_pos htop
  have hm_ub : (U₀.marker.read M).UB ⊥ (Asymptotic.const M.U (coordBase u F hs + u.allowance F p)) := by
    have hmark_eq : U₀.marker = testPi (fun _ : Fin 0 → Fin 1 =>
        u.marks.pull (detTapeFleet u F hs).work.loc + (detTapeFleet u F hs).work.aux) := by
      change (testPi fun _ : Fin 0 → Fin 1 => u.marks).pull (sliceFleet (fun _ : Fin 0 → Fin 1 => u) (fun _ => F) hs).work.loc +
        testPi (fun _ : Fin 0 → Fin 1 => (detTapeFleet u F hs).work.aux) = _
      simp only [testPi, map_sum, map_add, Finset.sum_add_distrib]
      refine congrArg (· + _) (Finset.sum_congr rfl fun q _ => ?_)
      exact (test_pull_pull (localPi (fun _ : Fin 0 → Fin 1 => u.A) q)
          (sliceFleet (fun _ : Fin 0 → Fin 1 => u) (fun _ => F) hs).work.loc _).trans
        ((test_pull_congr _ _ rfl _).trans
          (test_pull_pull (detTapeFleet u F hs).work.loc
            (localPi (fun _ : Fin 0 → Fin 1 => (detTapeFleet u F hs).work.env) q) _).symm)
    rw [hmark_eq]
    have hsum := read_testPi_ub M
      (fun _ : Fin 0 → Fin 1 => u.marks.pull (detTapeFleet u F hs).work.loc + (detTapeFleet u F hs).work.aux)
      (fun _ : Fin 0 → Fin 1 => coordBase u F hs + u.allowance F p)
      (fun _ : Fin 0 → Fin 1 => det_low_bound u F hs M hm)
    simp only [Finset.univ_unique, Finset.sum_singleton] at hsum
    exact hsum
  rw [Test.read_add]
  have hsup := hm_ub.sup hp
  rw [sup_idem, ← (Asymptotic.const M.U).map_add] at hsup
  exact hsup.weaken (Asymptotic.const_le.mpr (le_of_eq (by
    simp only [Joint.scale, Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one, mul_one,
      Packets.prefixRate, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul])))

set_option maxHeartbeats 800000 in
theorem single_at_top {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (W : WindowPrice.System K)
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)
    {top E_val : ℝ} (htop : 0 ≤ top) (hm : ∀ i, top ≤ u.top i) (hu : top ≤ levelTop H₀ d)
    (hE : ∀ M : ScaledModel W.v₀ 0,
      (u.leaves M top).UB ⊥ (Asymptotic.const M.U (top * (E_val + u.length)))) :
    W.C.cost (coordMarkerTest u F hs + coordModTest u F hs top 0) ≤
      coordBase u F hs + u.allowance F p + top * E_val := by
  refine cold_ub W fun M => ?_
  have hhi := det_high_bound u F hs M htop hm (hE M) hu
    (singleModQuery (K := K) (J := J) (b := b) 0 top) (fun _ => le_rfl)
  have hteq : coordMarkerTest u F hs + coordModTest u F hs top 0 =
      (u.marks.pull (detTapeFleet u F hs).work.loc + (detTapeFleet u F hs).work.aux) +
        outputs (singleModQuery (K := K) (J := J) (b := b) 0 top) (vector_typed (detTapeFleet u F hs)) := by
    change coordMarkerTest u F hs + _ = coordMarkerTest u F hs + _
    refine congrArg (coordMarkerTest u F hs + ·) ?_
    unfold coordModTest outputs singleModQuery Test.tap
    refine Finset.sum_congr rfl fun i _ => congrArg (fun z => Test.run (.tap z) top) (Tap.ext rfl rfl rfl)
  have hb : (detTapeFleet u F hs).work.base + Alphabet.capacity S u.key u.bands u.top + u.allowance F p +
      top * ((E_val + u.length) - u.length) = coordBase u F hs + u.allowance F p + top * E_val := by
    unfold coordBase; ring
  rw [hteq]
  exact hhi.weaken (Asymptotic.const_le.mpr hb.le)

theorem single_empty_at_mid {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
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
      δ_bound * ((n_kit : ℝ) * J.mass))
    (m_val : ℕ) [NeZero m_val]
    (hm_div : ∀ u : Fin n_kit, m_val ∣ multiLeaf_uMod r_kit (a₀ q) (b₀ q) u) :
    let u := multiLeafInitTape r_kit f_sec t_top a₀ b₀ q
    let F_impl := multiLeafFactory r_kit F₀
    let hs₀ : ∀ (q_u : PUnit.{1}) (l : Parts X_m Z₀) (i : Fin n_kit),
        (fun p : Parts X_m Z₀ × Fin n_kit => f_sec p.1)
          (pairProj (Parts X_m Z₀) n_kit q_u l i) = f_sec l := fun _ _ _ => rfl
    let A_q := Pool.amount v_kit T_kit n_kit (Pool.denom (Bool × Cell X_m) Z₀ * d_kit)
      (Pool.denom (Bool × Cell X_m) Z₀ * a₀ q) (Pool.denom (Bool × Cell X_m) Z₀ * b₀ q)
    coordBase u F_impl hs₀ +
      (n_kit : ℝ) * J.mass *
        ((top / 2) * ((Module.finrank ℚ E : ℝ) * (A_q + Real.log (m_val : ℝ))) - δ_bound) ≤
      W.C.cost (coordFullTest u F_impl hs₀ top m_val + coordModTest u F_impl hs₀ (top / 2) 0) := by
  intro u F_impl hs₀ A_q
  let a₁ : (Fin 0 → Fin 1) → ℕ := fun _ => a₀ q
  let b₁ : (Fin 0 → Fin 1) → ℕ := fun _ => b₀ q
  haveI : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  have hlog : r_kit.ctx.logSize (poolKit_fullExtent r_kit (a₀ q) (b₀ q)) =
      (Module.finrank ℚ E : ℝ) * ((n_kit : ℝ) * A_q) :=
    multiLeaf_amount_eq_logSize r_kit (a₀ q) (b₀ q)
  have hcard1 : (Fintype.card (Fin 0 → Fin 1) : ℝ) = 1 := by simp
  let C_triv : Menu E PEmpty PEmpty PUnit 0 1 :=
    { R := { U := ∅, cluster := PEmpty.elim, envelope := ⟨1, 2, by norm_num, by norm_num⟩,
             bound := fun _ h => False.elim (Finset.notMem_empty _ h),
             sep := fun _ _ => PEmpty.elim ‹_›,
             slots := PEmpty.elim, pos := PEmpty.elim, D := PEmpty.elim,
             inside := fun _ => PEmpty.elim ‹_›, τ := PEmpty.elim,
             apart := fun _ => PEmpty.elim ‹_›, shift := PEmpty.elim, q := PEmpty.elim }
      N := 1, ask := PEmpty.elim, cap := fun _ h => False.elim (Finset.notMem_empty _ h),
      weight := fun _ _ _ => 0, r := fun _ => Real.exp A_q, pos := fun _ => Real.exp_pos _ }
  have hC_slope : C_triv.slope 1 = (Module.finrank ℚ E : ℝ) * A_q := by
    unfold Menu.slope; simp [C_triv, Finset.sum_const, Finset.card_univ, Embeddings.card]
  have hC_slopem : C_triv.slope m_val = (Module.finrank ℚ E : ℝ) * (A_q - Real.log (m_val : ℝ)) := by
    unfold Menu.slope; simp [C_triv, Finset.sum_const, Finset.card_univ, Embeddings.card]; ring
  let passes₀ : Fin 0 → PUnit → Fin 1 →
      List (Pass E (Parts X_m Z₀ × Fin n_kit) (pairProj (Parts X_m Z₀) n_kit) t_top) :=
    fun r => Fin.elim0 r
  have hls := globalPackets_empty_lowerStart (Λ := PUnit.{1}) (σ := PUnit.{1})
    r_kit F₀ hf_mass t_top a₁ b₁ (fun _ => ha₀) (fun _ => hb₀) passes₀ W C_triv
    (fun _ => m_val) top 0 δ_bound (fun _ => s_open) (fun _ => ε_aux)
    hJ (fun _ => hs_nn) htop he0 (fun _ => hε_aux) (fun _ => hs_open) (fun _ => hHf)
    PUnit.unit (fun _ => hm_div) (by
      dsimp only
      simp only [Finset.univ_unique, Finset.sum_singleton, Joint.scale, Fintype.card_fun,
        Fintype.card_fin, pow_zero, Nat.cast_one, mul_one, zero_add, hC_slope, a₁, b₁]
      rw [hlog] at hδ ⊢
      nlinarith only [hδ])
  unfold Packets.error at hls
  let q₀ : Fin 0 → Fin 1 := fun r => Fin.elim0 r
  let init₁ := multiLeafInitTape r_kit f_sec t_top a₁ b₁
  have hbase_eq :
      (globalPage init₁ passes₀ (fun _ => F_impl) hs₀ (fun _ => none)).base = coordBase u F_impl hs₀ := by
    dsimp only [globalPage, page, globalFleet, fleetPi, stagePi, coordBase]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rfl
  have hiso_dom : (Env.pi fun q' : Fin 0 → Fin 1 =>
      (detTapeFleet (coordTape init₁ passes₀ (fun _ => none) q') F_impl hs₀).work.env).IsIso
      (detTapeFleet u F_impl hs₀).work.env
      { toFun := fun f => f q₀
        invFun := fun y _ => y
        left_inv := fun f => funext fun q' => by rw [Subsingleton.elim q' q₀]
        right_inv := fun _ => rfl } := by
    intro I x y
    constructor
    · intro h; exact h q₀
    · intro h q'; rw [Subsingleton.elim q' q₀]; exact h
  have hcost_eq :
      W.C.cost (plain (m := fun _ : Fin 0 => 1)
        (globalPackets init₁ passes₀ (fun _ => F_impl) hs₀ (fun _ => Cut.full J) (fun _ => le_rfl)
          (fun _ => m_val) top J.mass 0 (fun _ => none)).c
        (globalPackets init₁ passes₀ (fun _ => F_impl) hs₀ (fun _ => Cut.full J) (fun _ => le_rfl)
          (fun _ => m_val) top J.mass 0 (fun _ => none)).Φ
        (globalPackets init₁ passes₀ (fun _ => F_impl) hs₀ (fun _ => Cut.full J) (fun _ => le_rfl)
          (fun _ => m_val) top J.mass 0 (fun _ => none)).typed
        ((globalPackets init₁ passes₀ (fun _ => F_impl) hs₀ (fun _ => Cut.full J) (fun _ => le_rfl)
          (fun _ => m_val) top J.mass 0 (fun _ => none)).T PUnit.unit)
        (top / 2)) =
      W.C.cost (coordFullTest u F_impl hs₀ top m_val + coordModTest u F_impl hs₀ (top / 2) 0) := by
    rw [← W.C_transfer.cost_iso hiso_dom]
    congr 1
    rw [globalPackets_T_eq_testPi init₁ passes₀ (fun _ => F_impl) hs₀ (fun _ => m_val) top J.mass 0 (fun _ => none) PUnit.unit]
    rw [map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [testPi, Finset.univ_unique, Finset.sum_singleton]
      exact test_pull_congr _ _ rfl _
    · simp only [coordModTest, map_sum, Finset.univ_unique, Finset.sum_singleton, Test.tap,
        Test.pull_run, Cmd.pull, Tap.pull]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine congrArg (fun z => Test.run (.tap z) (top / 2)) (Tap.ext rfl (funext fun x => ?_) rfl)
      exact Joint.single (globalPage init₁ passes₀ (fun _ => F_impl) hs₀ (fun _ => none)) i q₀ x
  dsimp (config := { proj := false }) only at hls
  erw [hcost_eq] at hls
  have hsc_pos : 0 < (n_kit : ℝ) * J.mass := mul_pos (Nat.cast_pos.mpr (NeZero.pos n_kit)) hJ
  have hbase_pkt :
      (globalPackets init₁ passes₀ (fun _ => F_impl) hs₀ (fun _ => Cut.full J) (fun _ => le_rfl)
        (fun _ => m_val) top J.mass 0 (fun _ => none)).base PUnit.unit =
      coordBase u F_impl hs₀ / ((n_kit : ℝ) * J.mass) +
        top * ((Module.finrank ℚ E : ℝ) * Real.log (m_val : ℝ)) := by
    change (globalPage init₁ passes₀ (fun _ => F_impl) hs₀ (fun _ => none)).base /
        Joint.scale 0 1 n_kit J.mass + (0 + top * Packets.prefixRate E m_val) = _
    rw [hbase_eq]
    simp only [Joint.scale, Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one, mul_one,
      zero_add, Packets.prefixRate, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  rw [hbase_pkt, hC_slopem, hcard1, mul_one] at hls
  have hmul := mul_le_mul_of_nonneg_left hls hsc_pos.le
  rw [mul_sub, mul_sub, mul_add, mul_div_cancel₀ _ hsc_pos.ne',
    mul_div_cancel₀ _ hsc_pos.ne'] at hmul
  linarith

theorem single_step_mid_le {K ι₀ P Z σ : Type} [Field K] [NumberField K]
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
    (m_val : ℕ)
    (hcop : ∀ r s' i', passes r s' i' = [] ∨ legal (passes r s' i') m_val)
    (hstep : ∀ (p_site : Fin G) (a : History G σ), Filled p_site.val a →
      ∀ s' q, total F₀ (coordTape init₀ passes a q) (passes p_site s' (q p_site)) ≤
        ϵ * ((b : ℝ) * J.mass))
    (hϵ : 0 ≤ ϵ) (hJ : 0 ≤ J.mass) (q : Fin G → Fin n)
    {i : ℕ} (hi : i ≤ G) {a : History G σ} (ha : Filled i a) :
    (W.C.cost (coordFullTest (init₀ q) F₀ hs₀ top m_val + coordModTest (init₀ q) F₀ hs₀ (top / 2) 0) -
      coordBase (init₀ q) F₀ hs₀) - (i : ℝ) * (ϵ * ((b : ℝ) * J.mass)) ≤
    W.C.cost (coordFullTest (coordTape init₀ passes a q) F₀ hs₀ top m_val +
      coordModTest (coordTape init₀ passes a q) F₀ hs₀ (top / 2) 0) -
      coordBase (coordTape init₀ passes a q) F₀ hs₀ := by
  let rQ : Fin b ⊕ Fin b → Query K (PUnit.{1} → Shadow.Vec K b) J :=
    Sum.elim (singleModQuery m_val top) (singleModQuery 0 (top / 2))
  have hnet_eq : ∀ u : Tape K ι₀ S₀ t_top,
      (slicePage (fun _ : PUnit.{1} => u) (fun _ => F₀) hs₀).net W rQ =
        W.C.cost (coordFullTest u F₀ hs₀ top m_val + coordModTest u F₀ hs₀ (top / 2) 0) -
          coordBase u F₀ hs₀ := by
    intro u
    unfold Page.net
    refine congrArg₂ (· - ·) ?_ ?_
    · let hiso : (slicePage (fun _ : PUnit.{1} => u) (fun _ => F₀) hs₀).env.IsIso
          (detTapeFleet u F₀ hs₀).work.env
          { toFun := fun f => f PUnit.unit
            invFun := fun y _ => y
            left_inv := fun _ => funext fun ⟨⟩ => rfl
            right_inv := fun _ => rfl } :=
        fun _ _ _ => ⟨fun h => h PUnit.unit, fun h ⟨⟩ => h⟩
      rw [← W.C_transfer.cost_iso hiso]
      congr 1
      rw [map_add, coordFullTest, map_add, coordMarkerTest, map_add, add_assoc]
      refine congrArg₂ (· + ·) ?_ ?_
      · change (testPi fun _ : PUnit.{1} => u.marks).pull _ +
            (testPi fun _ : PUnit.{1} => (detTapeFleet u F₀ hs₀).work.aux) =
            (u.marks.pull _).pull _ + _
        simp only [testPi, Finset.univ_unique, Finset.sum_singleton, test_pull_pull]
        rfl
      · simp only [outputs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, rQ, singleModQuery,
          coordModTest, map_sum, Test.tap, Test.pull_run, Cmd.pull, Tap.pull]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => congrArg (fun z => Test.run (.tap z) top) (Tap.ext rfl rfl rfl))
          (Finset.sum_congr rfl fun _ _ => congrArg (fun z => Test.run (.tap z) (top / 2)) (Tap.ext rfl rfl rfl))
    · simp only [slicePage, page, sliceFleet, stagePi, coordBase, Finset.univ_unique, Finset.sum_singleton]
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
      rcases hcop p_s s' (q p_s) with hnil | hleg
      · rw [hnil]; simp only [Output.play, List.foldl_nil]; exact le_add_of_nonneg_right (by positivity)
      · have hpl := slice_play_net_le_lower (fun _ : PUnit.{1} => coordTape init₀ passes a' q)
          (passes p_s s' (q p_s)) (fun _ => F₀) hs₀ W rQ ht₀ hHlow_nn hHlow_le hu hv
          (fun j => by rcases j with j | j; exact hleg; exact Or.inl rfl)
          (fun j => by rcases j with j | j; exact le_rfl; exact half_le_self htop)
        simp only [Finset.univ_unique, Finset.sum_singleton] at hpl
        exact hpl.trans (add_le_add le_rfl (hstep p_s a' hf s' q))
    have hih := ih (Nat.le_of_succ_le hi) hf
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

theorem single_uniform_error {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ} [NeZero b]
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (W : WindowPrice.System K)
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)
    {top A_q ε_0 δ_mid : ℝ} {m_val : ℕ}
    (hJ : 0 < J.mass) (htop : 0 < top) (hδ : 0 ≤ δ_mid)
    (h0 : W.C.cost (coordFullTest u F hs top m_val) ≤
      coordBase u F hs + (b : ℝ) * J.mass *
        (top * ((Module.finrank ℚ K : ℝ) * Real.log (m_val : ℝ)) + ε_0))
    (ht1 : W.C.cost (coordMarkerTest u F hs + coordModTest u F hs top 0) ≤
      coordBase u F hs + (b : ℝ) * J.mass * (top * ((Module.finrank ℚ K : ℝ) * A_q) + ε_0))
    (hmid : coordBase u F hs + (b : ℝ) * J.mass *
        ((top / 2) * ((Module.finrank ℚ K : ℝ) * (A_q + Real.log (m_val : ℝ))) - δ_mid) ≤
      W.C.cost (coordFullTest u F hs top m_val + coordModTest u F hs (top / 2) 0))
    {s : ℝ} (hs_mem : s ∈ Set.Icc 0 top) :
    |(W.C.cost (coordFullTest u F hs top m_val + coordModTest u F hs s 0) - coordBase u F hs) /
        ((b : ℝ) * J.mass) -
      top * ((Module.finrank ℚ K : ℝ) * Real.log (m_val : ℝ)) -
      s * ((Module.finrank ℚ K : ℝ) * (A_q - Real.log (m_val : ℝ)))| ≤
      ε_0 + 2 * δ_mid := by
  have hsc : 0 < (b : ℝ) * J.mass := mul_pos (Nat.cast_pos.mpr (NeZero.pos b)) hJ
  let g : ℝ → ℝ := fun z =>
    (W.C.cost (coordFullTest u F hs top m_val + coordModTest u F hs z 0) - coordBase u F hs) /
        ((b : ℝ) * J.mass) -
      top * ((Module.finrank ℚ K : ℝ) * Real.log (m_val : ℝ)) -
      z * ((Module.finrank ℚ K : ℝ) * (A_q - Real.log (m_val : ℝ)))
  have hconv : ConvexOn ℝ (Set.Icc 0 top) g := by
    refine ⟨convex_Icc _ _, fun x _ y _ a c ha hc hac => ?_⟩
    have hmix : Test.Mix a c
        (coordFullTest u F hs top m_val + coordModTest u F hs x 0)
        (coordFullTest u F hs top m_val + coordModTest u F hs y 0)
        (coordFullTest u F hs top m_val + coordModTest u F hs (a * x + c * y) 0) := by
      refine Test.Mix.add ?_ (Test.Mix.sum fun _ _ => .run le_rfl)
      convert Test.Mix.refl (coordFullTest u F hs top m_val) c using 1
      linarith
    have hcm := div_le_div_of_nonneg_right (W.C_mix ha hc hmix) hsc.le
    simp only [smul_eq_mul, g]
    have h1 : coordBase u F hs / ((b : ℝ) * J.mass) =
        a * (coordBase u F hs / ((b : ℝ) * J.mass)) + c * (coordBase u F hs / ((b : ℝ) * J.mass)) := by
      linear_combination -hac * (coordBase u F hs / ((b : ℝ) * J.mass))
    have h2 : top * ((Module.finrank ℚ K : ℝ) * Real.log (m_val : ℝ)) =
        a * (top * ((Module.finrank ℚ K : ℝ) * Real.log (m_val : ℝ))) +
        c * (top * ((Module.finrank ℚ K : ℝ) * Real.log (m_val : ℝ))) := by
      linear_combination -hac * (top * ((Module.finrank ℚ K : ℝ) * Real.log (m_val : ℝ)))
    rw [add_div, mul_div_assoc, mul_div_assoc] at hcm
    rw [sub_div, sub_div, sub_div]
    linarith
  have hg0 : g 0 ≤ ε_0 := by
    have hcz : W.C.cost (coordFullTest u F hs top m_val + coordModTest u F hs 0 0) =
        W.C.cost (coordFullTest u F hs top m_val) := by
      refine W.C_transfer.cost_congr fun L => ?_
      rw [Test.read_add, sup_eq_left]
      simp only [coordModTest, Test.read_sum, Test.read_tap]
      refine Finset.sup_le fun i _ => Read.le_iff.mpr fun V z hz => ?_
      rw [Tap.sees_read]
      have hd := hz.assigns.zero.map (fun _ x => (detTapeFleet u F hs).out PUnit.unit x i)
      exact ⟨hz.assigns, World.hasTapMod_of_at (a := 0)
        (hz.assigns.typed (.of_forall fun _ =>
          (((detTapeFleet u F hs).typed PUnit.unit).post (fun v => v i)).mono (Cut.full J).le))
        hd hd (by simp)⟩
    dsimp only [g]
    rw [hcz, zero_mul, sub_zero, sub_le_iff_le_add, div_le_iff₀ hsc]
    linarith
  have hg1 : g top ≤ ε_0 := by
    have hct : W.C.cost (coordFullTest u F hs top m_val + coordModTest u F hs top 0) =
        W.C.cost (coordMarkerTest u F hs + coordModTest u F hs top 0) := by
      refine W.C_transfer.cost_congr fun L => ?_
      simp only [coordFullTest, Test.read_add, sup_assoc]
      refine congrArg (_ ⊔ ·) (sup_eq_right.mpr ?_)
      simp only [coordModTest, Test.read_sum, Test.read_tap]
      refine Finset.sup_mono_fun fun i _ => Read.le_iff.mpr fun V z hz => ?_
      rw [Tap.sees_read] at hz ⊢
      exact ⟨hz.1, hz.2.dvd (dvd_zero _)⟩
    dsimp only [g]
    rw [hct]
    have hdiv : (W.C.cost (coordMarkerTest u F hs + coordModTest u F hs top 0) - coordBase u F hs) /
        ((b : ℝ) * J.mass) ≤ top * ((Module.finrank ℚ K : ℝ) * A_q) + ε_0 :=
      (div_le_iff₀ hsc).mpr (by linarith)
    linarith
  have hgm : -δ_mid ≤ g (top / 2) := by
    dsimp only [g]
    have hdiv : (top / 2) * ((Module.finrank ℚ K : ℝ) * (A_q + Real.log (m_val : ℝ))) - δ_mid ≤
        (W.C.cost (coordFullTest u F hs top m_val + coordModTest u F hs (top / 2) 0) - coordBase u F hs) /
          ((b : ℝ) * J.mass) :=
      (le_div_iff₀ hsc).mpr (by linarith)
    linarith
  have hhi : ∀ z ∈ Set.Icc 0 top, g z ≤ ε_0 := fun z hz => by
    have ht1' : 0 ≤ 1 - z / top := sub_nonneg.mpr ((div_le_one htop).mpr hz.2)
    have ht2' : 0 ≤ z / top := div_nonneg hz.1 htop.le
    have hc := hconv.2 ⟨le_rfl, htop.le⟩ ⟨htop.le, le_rfl⟩ ht1' ht2' (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ htop.ne'] at hc
    nlinarith [mul_le_mul_of_nonneg_left hg0 ht1', mul_le_mul_of_nonneg_left hg1 ht2']
  have hlo : -δ_mid - (ε_0 + δ_mid) ≤ g s := by
    have hmid_eq : (1 / 2 : ℝ) * s + (1 / 2 : ℝ) * (top - s) = top / 2 := by ring
    have hc := hconv.2 hs_mem ⟨sub_nonneg.mpr hs_mem.2, sub_le_self top hs_mem.1⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul, hmid_eq] at hc
    linarith [hhi (top - s) ⟨sub_nonneg.mpr hs_mem.2, sub_le_self top hs_mem.1⟩]
  exact abs_le.mpr ⟨by linarith, (hhi s hs_mem).trans (by linarith)⟩

end SubSlice

end
end Erdos137.FinalPlan
