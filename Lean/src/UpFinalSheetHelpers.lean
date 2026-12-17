import UpFinalOpenVar
import UpFinalStageNoBasal
import UpFinalStageTime
import UpFinalFillMenu
import UpFinalCloseLinear
import UpFinalCloseQuant
import UpChebPriceFinish
import UpJetGridPast
import PriceDifferent
import PriceKernel

/-!
# Sheet & StageRun Assembly Helpers (`UpFinalSheetHelpers`)

Standalone verified helpers supporting `UpFinalPlanSheet.lean`:
1. **`sphereTerm_eq_differentSum_arch` & `Signals.widths` / `Signals.rms` wrappers**:
   - `sphereTerm_eq_differentSum_arch`: `Width.sphereTerm E = differentSum hζ / 2 - archConstant / 2`.
   - `offset_eq_main_add_sphereTerm`, `current_square_eq_expect_ms`, `current_square_le_of_expect_ms`.
   - `current_square_le_Y_sq`, `current_square_le_Y_sq_of_slack`, `current_square_le_Y_sq_of_offset`,
     `signals_widths_of_exp_offset`, and `signals_rms_of_sphere` showing how `(C x).square` bounds from
     `Real.exp (W_leaf + Width.sphereTerm E + ε_kit) ^ 2` feed directly into `B.rms` and `B.widths`.
2. **`sheet_placement_of_grid` (`Sheet.Placement` / `OldLayout`)**:
   - `UpJetGridOrder` ordering lemmas (`candidate_lt_earlier_row`, `earlierOrFillerIndex`, `card_laterGridSlots_le`).
   - `sheet_placement_of_grid`, `sheet_placement_of_grid_len`, `sheet_oldLayout_of_grid` building
     `S.Placement` and `OldLayout` from a grid slot map checking `time`, `slot`, `part`, `band`,
     `volume`, `width`, and `count`.
   - `sheet_placement_of_past` & `sheet_oldLayout_of_past` specialized to `Erdos137.Price.Past.Index`,
     plus `sheet_placement_of_empty_old` & `sheet_oldLayout_of_empty_old`.
3. **`stageRun_budget_input_of_pi` (`StageRun.Budget`, `StageRun.Input`, `ReserveSteps`, `R₂`)**:
   - Quantifier-independent `StageRun.Budget C` constructors (`stageRun_budget_of_domain_cards`,
     `stageRun_budget_of_raw_bounds`, `stageRun_budget_of_rawSize_bounds`) with `rawSize` domain
     cardinality bounds ensuring `C` depends only on outer data + `(C₀, b₀_grid)`.
   - `StageRun.Input` constructors (`stageRun_input_of_varFirst`, `stageRun_input_of_varFirst_tray`,
     `stageRun_input_of_ctx_first`, `stageRun_input_of_pi_tray`) via `varFirst` / `r.ctx.first` /
     `Env.pi` residue coding and `Prior.tray`.
   - `ReserveSteps` & `R₂` / `joinedNoBasal` wiring helpers (`reserveRawTap`, `reserveNoBasal`,
     `reserveNoBasal_add_basal_read_eq`, `prefixGap_congr_read`, `mkReserveSteps_of_stageRun`,
     `reserveSteps_of_sharedBoard`).
-/

namespace Erdos137.FinalSheetHelpers

open NumberField Finset Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus WindowPrice Profile
open Erdos137.Relative Erdos137.Up Erdos137.Up.Calendar
open Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Calibration Erdos137.Calibration.Edge
open Erdos137.FinalOpen Erdos137.FinalStage Erdos137.FinalClose

open scoped Classical BigOperators

noncomputable section
set_option autoImplicit false

attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

/-! ### Part 1: `sphereTerm_eq_differentSum_arch` & `Signals.widths` / `Signals.rms` Wrappers -/

section SphereAndSignals

/-- Exact identification of `Width.sphereTerm E` with `differentSum hζ / 2 - archConstant / 2`. -/
theorem sphereTerm_eq_differentSum_arch {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field E] [NumberField E] [IsGalois ℚ E] [Algebra K E]
    {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
    (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Erdos137.Up.good K M) :
    Width.sphereTerm E = differentSum hζ / 2 - archConstant / 2 := by
  rw [Width.sphereTerm, different_total hζ hm hg hu, archConstant]

/-- Rewrites `Up.offset` cleanly in terms of `Width.sphereTerm E`. -/
theorem offset_eq_main_add_sphereTerm {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field E] [NumberField E] [IsGalois ℚ E] [Algebra K E]
    {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
    (hm : M.Prime) (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (hu : Erdos137.Up.good K M) {t : ℝ}
    {I : Type} [Fintype I] (V : I → Actual E) (fee : I → ℝ)
    (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
    (W : ℝ) (old : Parts X Z → ℝ) (i : I) (l : Parts X Z) :
    Up.offset hζ V fee D W old i l =
      portion l * W + (old l + (packet hζ 1 t ((D i).V l)).B) / (Fintype.card Gal(E/ℚ) : ℝ) +
        Width.sphereTerm E := by
  rw [Up.offset, sphereTerm_eq_differentSum_arch hζ hm hg hu]
  ring

/-- `Current.square` equals the expectation over `x : X` of `Width.ms (fun i => C.signal i x)`. -/
theorem current_square_eq_expect_ms {E X : Type} [Field E] [NumberField E]
    [Finite X] [Nonempty X] {A : Env X} {b : ℕ} {ω : ℝ} (C : Current E A b ω) :
    C.square = letI := Fintype.ofFinite X; 𝔼 x : X, Width.ms (fun i => C.signal i x) := by
  let _ := Fintype.ofFinite X
  unfold Current.square Width.ms
  have h1 : ∀ i : Fin b,
      (𝔼 σ : E →+* ℂ, 𝔼 x : X, ‖σ (C.signal i x : E)‖ ^ 2) =
        𝔼 x : X, 𝔼 σ : E →+* ℂ, ‖σ (C.signal i x : E)‖ ^ 2 := fun i =>
    Finset.expect_comm (s := (Finset.univ : Finset (E →+* ℂ))) (t := (Finset.univ : Finset X))
      (f := fun σ x => ‖σ (C.signal i x : E)‖ ^ 2)
  simp_rw [h1]
  exact Finset.expect_comm (s := (Finset.univ : Finset (Fin b))) (t := (Finset.univ : Finset X))
    (f := fun i x => 𝔼 σ : E →+* ℂ, ‖σ (C.signal i x : E)‖ ^ 2)

/-- Bounds `C.square` directly by bounding the expectation over `x : X` of `Width.ms`. -/
theorem current_square_le_of_expect_ms {E X : Type} [Field E] [NumberField E]
    [Finite X] [Nonempty X] {A : Env X} {b : ℕ} {ω bound : ℝ} (C : Current E A b ω)
    (hms : (letI := Fintype.ofFinite X; 𝔼 x : X, Width.ms (fun i => C.signal i x)) ≤ bound) :
    C.square ≤ bound := by
  rw [current_square_eq_expect_ms C]
  exact hms

/-- `Signals.rms` leaf inequality from a `Width.sphereTerm E` square bound, when `W_leaf` is bounded
by the main `(W - Δ_W)` and `(old l + B) / d_E` part of `Up.offset` and `ε_kit ≤ portion l * Δ_W`. -/
theorem current_square_le_Y_sq {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field E] [NumberField E] [IsGalois ℚ E] [Algebra K E]
    {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
    (hm : M.Prime) (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (hu : Erdos137.Up.good K M) {t : ℝ}
    {I : Type} [Fintype I] (V : I → Actual E) (fee : I → ℝ)
    (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
    {S_env : Type} [Finite S_env] [Nonempty S_env] {A_env : Env S_env} {b : ℕ} {ω : ℝ}
    {C : Current E A_env b ω} {W Δ_W W_leaf ε_kit Y : ℝ} {old : Parts X Z → ℝ}
    {i : I} {l : Parts X Z}
    (hsq : C.square ≤ Real.exp (W_leaf + Width.sphereTerm E + ε_kit) ^ 2)
    (hY_pos : 0 < Y)
    (hlog : Real.log Y = Up.offset hζ V fee D W old i l)
    (hW : W_leaf ≤
      portion l * (W - Δ_W) + (old l + (packet hζ 1 t ((D i).V l)).B) / (Fintype.card Gal(E/ℚ) : ℝ))
    (hε : ε_kit ≤ portion l * Δ_W) :
    C.square ≤ Y ^ 2 := by
  have hexp_le_log : W_leaf + Width.sphereTerm E + ε_kit ≤ Real.log Y := by
    rw [hlog, offset_eq_main_add_sphereTerm hζ hm hg hu]
    linarith
  have hexp_le_Y : Real.exp (W_leaf + Width.sphereTerm E + ε_kit) ≤ Y := by
    calc Real.exp (W_leaf + Width.sphereTerm E + ε_kit)
        ≤ Real.exp (Real.log Y) := Real.exp_le_exp.mpr hexp_le_log
      _ = Y := Real.exp_log hY_pos
  have hsq_le : Real.exp (W_leaf + Width.sphereTerm E + ε_kit) ^ 2 ≤ Y ^ 2 := by
    nlinarith [Real.exp_pos (W_leaf + Width.sphereTerm E + ε_kit)]
  exact hsq.trans hsq_le

/-- Variant of `current_square_le_Y_sq` taking the stronger slack condition
`ε_kit + Real.exp (-(G : ℝ) ^ 90) ≤ portion l * Δ_W`. -/
theorem current_square_le_Y_sq_of_slack {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field E] [NumberField E] [IsGalois ℚ E] [Algebra K E]
    {M X Z G : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
    (hm : M.Prime) (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (hu : Erdos137.Up.good K M) {t : ℝ}
    {I : Type} [Fintype I] (V : I → Actual E) (fee : I → ℝ)
    (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
    {S_env : Type} [Finite S_env] [Nonempty S_env] {A_env : Env S_env} {b : ℕ} {ω : ℝ}
    {C : Current E A_env b ω} {W Δ_W W_leaf ε_kit Y : ℝ} {old : Parts X Z → ℝ}
    {i : I} {l : Parts X Z}
    (hsq : C.square ≤ Real.exp (W_leaf + Width.sphereTerm E + ε_kit) ^ 2)
    (hY_pos : 0 < Y)
    (hlog : Real.log Y = Up.offset hζ V fee D W old i l)
    (hW : W_leaf ≤
      portion l * (W - Δ_W) + (old l + (packet hζ 1 t ((D i).V l)).B) / (Fintype.card Gal(E/ℚ) : ℝ))
    (hε : ε_kit + Real.exp (-(G : ℝ) ^ 90) ≤ portion l * Δ_W) :
    C.square ≤ Y ^ 2 :=
  current_square_le_Y_sq hζ hm hg hu V fee D hsq hY_pos hlog hW
    (le_trans (le_add_of_nonneg_right (Real.exp_pos _).le) hε)

/-- Offset-form `Signals.rms` leaf inequality when `W_leaf + Width.sphereTerm E` is compared
directly against `Up.offset ... (W - Δ_W) ...` (which already contains `differentSum hζ / 2 - archConstant / 2`). -/
theorem current_square_le_Y_sq_of_offset {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {M X Z G : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
    {I : Type} [Fintype I] (V : I → Actual E) (fee : I → ℝ)
    (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
    {S_env : Type} [Finite S_env] [Nonempty S_env] {A_env : Env S_env} {b : ℕ} {ω : ℝ}
    {C : Current E A_env b ω} {W Δ_W W_leaf ε_kit Y : ℝ} {old : Parts X Z → ℝ}
    {i : I} {l : Parts X Z}
    (hsq : C.square ≤ Real.exp (W_leaf + Width.sphereTerm E + ε_kit) ^ 2)
    (hY_pos : 0 < Y)
    (hlog : Real.log Y = Up.offset hζ V fee D W old i l)
    (hW : W_leaf + Width.sphereTerm E ≤ Up.offset hζ V fee D (W - Δ_W) old i l)
    (hε : ε_kit + Real.exp (-(G : ℝ) ^ 90) ≤ portion l * Δ_W) :
    C.square ≤ Y ^ 2 := by
  have hexp_le_log : W_leaf + Width.sphereTerm E + ε_kit ≤ Real.log Y := by
    have hε' : ε_kit ≤ portion l * Δ_W := le_trans (le_add_of_nonneg_right (Real.exp_pos _).le) hε
    have hoff : Up.offset hζ V fee D (W - Δ_W) old i l + portion l * Δ_W =
        Up.offset hζ V fee D W old i l := by
      unfold Up.offset
      ring
    rw [hlog, ← hoff]
    exact add_le_add hW hε'
  have hexp_le_Y : Real.exp (W_leaf + Width.sphereTerm E + ε_kit) ≤ Y := by
    calc Real.exp (W_leaf + Width.sphereTerm E + ε_kit)
        ≤ Real.exp (Real.log Y) := Real.exp_le_exp.mpr hexp_le_log
      _ = Y := Real.exp_log hY_pos
  have hsq_le : Real.exp (W_leaf + Width.sphereTerm E + ε_kit) ^ 2 ≤ Y ^ 2 := by
    nlinarith [Real.exp_pos (W_leaf + Width.sphereTerm E + ε_kit)]
  exact hsq.trans hsq_le

/-- Proves `B.widths hζ V fee D m` when `B.Y j i l = Real.exp (Up.offset hζ V fee D (B.W j) (B.old j) i l)`. -/
theorem signals_widths_of_exp_offset {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [IsTotallyComplex E] {M X Z G : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
    {I : Type} [Fintype I] {V : I → Actual E} {fee : I → ℝ}
    {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    (B : Signals I E X Z G) (m : ℕ) (hG : 1 ≤ (G : ℝ))
    (hY : ∀ j i l, B.Y j i l = Real.exp (Up.offset hζ V fee D (B.W j) (B.old j) i l))
    (hlo : ∀ j i l, Real.log (G : ℝ) ≤ Up.offset hζ V fee D (B.W j) (B.old j) i l)
    (hhi : ∀ j i l, Up.offset hζ V fee D (B.W j) (B.old j) i l ≤ (G : ℝ) ^ m) :
    B.widths hζ V fee D m := by
  have hG_pos : (0 : ℝ) < G := lt_of_lt_of_le zero_lt_one hG
  refine ⟨fun j i l => ?_, fun j i l => ?_, fun j i l => ?_⟩
  · rw [hY j i l, ← Real.exp_log hG_pos]
    exact Real.exp_le_exp.mpr (hlo j i l)
  · rw [hY j i l, Real.log_exp]
  · rw [hY j i l, Real.log_exp]
    exact hhi j i l

/-- Package `B.widths hζ V fee D m` together with `B.rms` directly into leaf `Current.square ≤ (B.Y ...)^2`. -/
theorem signals_rms_of_sphere {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E] [Algebra K E]
    {M X Z G : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
    (hm : M.Prime) (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤)
    (hu : Erdos137.Up.good K M) {t : ℝ}
    {I : Type} [Fintype I] {V : I → Actual E} {fee : I → ℝ}
    {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    (B : Signals I E X Z G) {m : ℕ} (hwid : B.widths hζ V fee D m) (hG : 1 ≤ (G : ℝ))
    (W_leaf ε_kit : MarkIndex B.J I X Z → ℝ) (Δ_W : B.J → ℝ)
    (hsq : ∀ x, (B.C x).square ≤ Real.exp (W_leaf x + Width.sphereTerm E + ε_kit x) ^ 2)
    (hW : ∀ x, W_leaf x ≤
      portion x.2.2 * (B.W x.1 - Δ_W x.1) +
        (B.old x.1 x.2.2 + (packet hζ 1 t ((D x.2.1).V x.2.2)).B) / (Fintype.card Gal(E/ℚ) : ℝ))
    (hε : ∀ x, ε_kit x + Real.exp (-(G : ℝ) ^ 90) ≤ portion x.2.2 * Δ_W x.1) :
    ∀ x : MarkIndex B.J I X Z, (B.C x).square ≤ (B.Y x.1 x.2.1 x.2.2) ^ 2 := by
  intro x
  have hY_pos : 0 < B.Y x.1 x.2.1 x.2.2 := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hG) (hwid.1 x.1 x.2.1 x.2.2)
  exact current_square_le_Y_sq_of_slack hζ hm hg hu V fee D (hsq x) hY_pos
    (hwid.2.1 x.1 x.2.1 x.2.2) (hW x) (hε x)

end SphereAndSignals

/-! ### Part 2: `sheet_placement_of_grid` (`Sheet.Placement` & `OldLayout`) -/

section GridPlacement

/-- Every slot on a strictly smaller `Fin G` row `q < p` (hence earlier in frequency/time, larger in
`rowIndex`) lies strictly after `candidate G M F (p, u)`. -/
theorem candidate_lt_earlier_row {G M F : ℕ} {p q : Fin G} (hq : q < p) (u : Fin M)
    (k : Fin M ⊕ Fin F) :
    (candidate G M F (p, u)).val < (rowIndex G M F (q, k)).val :=
  earlier_row hq (.inl u) k

/-- Embedding of all strictly earlier grid levels (`q < p`) and all level-`p` fillers (`Fin F`)
into the subtype `{j : Fin (G * (M + F)) // candidate G M F (p, u) < j}`. -/
def earlierOrFillerIndex (G M F : ℕ) (p : Fin G) (u : Fin M) :
    ({q : Fin G // q < p} × (Fin M ⊕ Fin F)) ⊕ Fin F ↪
      {j : Fin (G * (M + F)) // candidate G M F (p, u) < j} where
  toFun
    | .inl (⟨q, hq⟩, k) => ⟨rowIndex G M F (q, k), candidate_lt_earlier_row hq u k⟩
    | .inr f => ⟨filler G M F (p, f), before_fillers p u f⟩
  inj' := by
    rintro (⟨⟨q₁, hq₁⟩, k₁⟩ | f₁) (⟨⟨q₂, hq₂⟩, k₂⟩ | f₂) h
    · have hval : rowIndex G M F (q₁, k₁) = rowIndex G M F (q₂, k₂) := congrArg Subtype.val h
      have hp := (rowIndex G M F).injective hval
      rcases Prod.mk.inj hp with ⟨hqeq, hkeq⟩
      subst hqeq; subst hkeq; rfl
    · have hval : rowIndex G M F (q₁, k₁) = rowIndex G M F (p, .inr f₂) := congrArg Subtype.val h
      have hp := (rowIndex G M F).injective hval
      exact False.elim ((ne_of_lt hq₁) (Prod.mk.inj hp).1)
    · have hval : rowIndex G M F (p, .inr f₁) = rowIndex G M F (q₂, k₂) := congrArg Subtype.val h
      have hp := (rowIndex G M F).injective hval
      exact False.elim ((ne_of_gt hq₂) (Prod.mk.inj hp).1)
    · have hval : filler G M F (p, f₁) = filler G M F (p, f₂) := congrArg Subtype.val h
      have hf := (filler G M F).injective hval
      exact congrArg Sum.inr (Prod.mk.inj hf).2

/-- The cardinality of later grid slots `{j : Fin (G * (M + F)) // i₀ < j}` is at most `G * (M + F)`. -/
theorem card_laterGridSlots_le {G M F : ℕ} (i₀ : Fin (G * (M + F))) :
    Fintype.card {j : Fin (G * (M + F)) // i₀ < j} ≤ G * (M + F) :=
  (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)

/-- General `Sheet.Placement` constructor from a slot map `slot : ↥S.old → β` that is injective on
each `(j, k)` fiber, verifying `time`, `slot`, `part`, `band`, `volume`, `width`, and `count`. -/
def sheet_placement_of_grid {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M_cy : ℕ} [IsGalois ℚ E] [NeZero M_cy] {ζ : E} {hζ : IsPrimitiveRoot ζ M_cy} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D} (S : Sheet A G)
    {β : Type} [Fintype β] (d : β → Band) (r' : β → Parts X Z) (θ : ℝ)
    (hκ : S.B.κ = Real.exp (-θ))
    (slot : ↥S.old → β)
    (hpart : ∀ i : ↥S.old, r' (slot i) = (S.key i).2.2)
    (hband : ∀ i : ↥S.old, S.core i = d (slot i))
    (hinj : ∀ (j : MarkIndex S.B.J I X Z) (k : Fin (batch G)) (i₁ i₂ : ↥S.old),
      S.key i₁.val = j → S.tier i₁.val = k →
      S.key i₂.val = j → S.tier i₂.val = k →
      slot i₁ = slot i₂ → i₁ = i₂)
    (hvol : ∀ (j : MarkIndex S.B.J I X Z) (k : Fin (batch G)),
      (∑ i ∈ (Finset.univ.filter (fun i : ↥S.old => S.key i.val = j)) with S.tier i.val = k,
        (S.core i).len) = S.B.old j.1 j.2.2)
    (hsum_len : (∑ b : β, (d b).len) ≤ (G : ℝ) ^ 80 / 2)
    (hcard : 4 * (Fintype.card β : ℝ) ≤ (G : ℝ) ^ 80) :
    S.Placement d r' θ where
  time := hκ
  slot := slot
  part := hpart
  band := hband
  volume := hvol
  width := fun j => by
    let k₀ : Fin (batch G) := ⟨0, Calendar.batch_pos G⟩
    let F : Finset ↥S.old :=
      (Finset.univ.filter (fun i : ↥S.old => S.key i.val = j)).filter (fun i => S.tier i.val = k₀)
    have hF_inj : Set.InjOn slot (F : Set ↥S.old) := by
      intro i₁ hi₁ i₂ hi₂ hslot
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hi₁ hi₂
      exact hinj j k₀ i₁ i₂ hi₁.1.2 hi₁.2 hi₂.1.2 hi₂.2 hslot
    have hbold : S.B.old j.1 j.2.2 = ∑ i ∈ F, (d (slot i)).len := by
      rw [← hvol j k₀]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hband i]
    have hnn : 0 ≤ S.B.old j.1 j.2.2 := by
      rw [hbold]
      exact Finset.sum_nonneg fun i _ => (d (slot i)).len_pos.le
    have him : (F.image slot).sum (fun b => (d b).len) = ∑ i ∈ F, (d (slot i)).len :=
      Finset.sum_image hF_inj
    rw [abs_of_nonneg hnn, hbold, ← him]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (F.image slot))
      (fun b _ _ => (d b).len_pos.le)).trans hsum_len
  count := fun j k => by
    let F : Finset ↥S.old :=
      (Finset.univ.filter (fun i : ↥S.old => S.key i.val = j)).filter (fun i => S.tier i.val = k)
    have hF_inj : Set.InjOn slot (F : Set ↥S.old) := by
      intro i₁ hi₁ i₂ hi₂ hslot
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hi₁ hi₂
      exact hinj j k i₁ i₂ hi₁.1.2 hi₁.2 hi₂.1.2 hi₂.2 hslot
    have hle : F.card ≤ Fintype.card β := by
      rw [← Finset.card_image_of_injOn hF_inj]
      exact Finset.card_le_univ _
    have hleR : (F.card : ℝ) ≤ Fintype.card β := by exact_mod_cast hle
    exact (mul_le_mul_of_nonneg_left hleR (by norm_num)).trans hcard

/-- Variant of `sheet_placement_of_grid` where `volume` is stated directly in terms of
`(d (slot i)).len` rather than `(S.core i).len`. -/
def sheet_placement_of_grid_len {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M_cy : ℕ} [IsGalois ℚ E] [NeZero M_cy] {ζ : E} {hζ : IsPrimitiveRoot ζ M_cy} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D} (S : Sheet A G)
    {β : Type} [Fintype β] (d : β → Band) (r' : β → Parts X Z) (θ : ℝ)
    (hκ : S.B.κ = Real.exp (-θ))
    (slot : ↥S.old → β)
    (hpart : ∀ i : ↥S.old, r' (slot i) = (S.key i).2.2)
    (hband : ∀ i : ↥S.old, S.core i = d (slot i))
    (hinj : ∀ (j : MarkIndex S.B.J I X Z) (k : Fin (batch G)) (i₁ i₂ : ↥S.old),
      S.key i₁.val = j → S.tier i₁.val = k →
      S.key i₂.val = j → S.tier i₂.val = k →
      slot i₁ = slot i₂ → i₁ = i₂)
    (hvol : ∀ (j : MarkIndex S.B.J I X Z) (k : Fin (batch G)),
      (∑ i ∈ (Finset.univ.filter (fun i : ↥S.old => S.key i.val = j)) with S.tier i.val = k,
        (d (slot i)).len) = S.B.old j.1 j.2.2)
    (hsum_len : (∑ b : β, (d b).len) ≤ (G : ℝ) ^ 80 / 2)
    (hcard : 4 * (Fintype.card β : ℝ) ≤ (G : ℝ) ^ 80) :
    S.Placement d r' θ :=
  sheet_placement_of_grid S d r' θ hκ slot hpart hband hinj
    (fun j k => by
      rw [← hvol j k]
      exact Finset.sum_congr rfl fun i _ => congrArg Band.len (hband i))
    hsum_len hcard

/-- Lift a `Sheet.Placement` obtained from `sheet_placement_of_grid` directly to `OldLayout`
for `S.assemble g Y hY A₁ U₁ hU₁`. -/
def sheet_oldLayout_of_grid {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M_cy N : ℕ} [IsGalois ℚ E] [IsTotallyComplex E] [NeZero M_cy]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M_cy} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D} {W : WindowPrice.System E}
    (S : Sheet A G) (g : S.Seed W N) (Y : Stage E S.fleet.work.env) (hY : Y.Flat)
    {Z₁ : Type} [Finite Z₁] [Nonempty Z₁] (A₁ : Env Z₁) (U₁ : Test E A₁) (hU₁ : U₁.Pure)
    {β : Type} [Fintype β] (d : β → Band) (r' : β → Parts X Z) (θ : ℝ)
    (hκ : S.B.κ = Real.exp (-θ))
    (slot : ↥S.old → β)
    (hpart : ∀ i : ↥S.old, r' (slot i) = (S.key i).2.2)
    (hband : ∀ i : ↥S.old, S.core i = d (slot i))
    (hinj : ∀ (j : MarkIndex S.B.J I X Z) (k : Fin (batch G)) (i₁ i₂ : ↥S.old),
      S.key i₁.val = j → S.tier i₁.val = k →
      S.key i₂.val = j → S.tier i₂.val = k →
      slot i₁ = slot i₂ → i₁ = i₂)
    (hvol : ∀ (j : MarkIndex S.B.J I X Z) (k : Fin (batch G)),
      (∑ i ∈ (Finset.univ.filter (fun i : ↥S.old => S.key i.val = j)) with S.tier i.val = k,
        (S.core i).len) = S.B.old j.1 j.2.2)
    (hsum_len : (∑ b : β, (d b).len) ≤ (G : ℝ) ^ 80 / 2)
    (hcard : 4 * (Fintype.card β : ℝ) ≤ (G : ℝ) ^ 80) :
    OldLayout hζ V U fee D A d r' θ (S.assemble g Y hY A₁ U₁ hU₁) :=
  S.layout g Y hY A₁ U₁ hU₁
    (sheet_placement_of_grid S d r' θ hκ slot hpart hband hinj hvol hsum_len hcard)

/-- Length sum bound for `Past.old m i₀ x w hw` when `4 ≤ G`, `N_grid ≤ G ^ 4`,
`Fintype.card ((↥m.s ⊕ Unit) × Parts X Z) ≤ G`, `Real.log t ≤ G / 2`, and `∀ j, w j ≤ G / 2`. -/
theorem past_sum_len_le {t : ℝ} {N_grid G X Z : ℕ} (m : Mesh t)
    (i₀ : Fin N_grid) (x : {j : Fin N_grid // i₀ < j} → ℝ)
    (w : Fin N_grid → ℝ) (hw : ∀ j, 0 < w j)
    (hG : 4 ≤ G) (hN : N_grid ≤ G ^ 4)
    (hm : Fintype.card ((↥m.s ⊕ Unit) × Parts X Z) ≤ G)
    (ht : Real.log t ≤ (G : ℝ) / 2) (hu : ∀ j, w j ≤ (G : ℝ) / 2) :
    (∑ u : Past.Index m i₀ X Z, (Past.old m i₀ x w hw u).len) ≤ (G : ℝ) ^ 80 / 2 := by
  have hg : (4 : ℝ) ≤ G := by exact_mod_cast hG
  have hc : (Fintype.card (Past.Index m i₀ X Z) : ℝ) ≤ (G : ℝ) ^ 5 := by
    exact_mod_cast Past.count m i₀ hN hm
  have hv : (∑ u : Past.Index m i₀ X Z, (Past.old m i₀ x w hw u).len) ≤
      (Fintype.card (Past.Index m i₀ X Z) : ℝ) * ((G : ℝ) / 2) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ)
        (fun u _ => Past.width_le m i₀ x w hw ht hu (X := X) (Y := Z) u))
  have hpow : (G : ℝ) ^ 6 ≤ (G : ℝ) ^ 80 := pow_le_pow_right₀ (by linarith) (by decide)
  calc (∑ u : Past.Index m i₀ X Z, (Past.old m i₀ x w hw u).len)
      ≤ (Fintype.card (Past.Index m i₀ X Z) : ℝ) * ((G : ℝ) / 2) := hv
    _ ≤ (G : ℝ) ^ 5 * ((G : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_right hc (by linarith)
    _ = (G : ℝ) ^ 6 / 2 := by ring
    _ ≤ (G : ℝ) ^ 80 / 2 := div_le_div_of_nonneg_right hpow (by norm_num)

/-- Card bound `4 * Fintype.card (Past.Index m i₀ X Z) ≤ (G : ℝ) ^ 80`. -/
theorem past_card_le {t : ℝ} {N_grid G X Z : ℕ} (m : Mesh t)
    (i₀ : Fin N_grid) (hG : 4 ≤ G) (hN : N_grid ≤ G ^ 4)
    (hm : Fintype.card ((↥m.s ⊕ Unit) × Parts X Z) ≤ G) :
    4 * (Fintype.card (Past.Index m i₀ X Z) : ℝ) ≤ (G : ℝ) ^ 80 := by
  have hg : (4 : ℝ) ≤ G := by exact_mod_cast hG
  have hc : (Fintype.card (Past.Index m i₀ X Z) : ℝ) ≤ (G : ℝ) ^ 5 := by
    exact_mod_cast Past.count m i₀ hN hm
  have hpow : (G : ℝ) ^ 6 ≤ (G : ℝ) ^ 80 := pow_le_pow_right₀ (by linarith) (by decide)
  calc 4 * (Fintype.card (Past.Index m i₀ X Z) : ℝ)
      ≤ (G : ℝ) * (G : ℝ) ^ 5 := by
        exact mul_le_mul hg hc (Nat.cast_nonneg _) (by linarith)
    _ = (G : ℝ) ^ 6 := by ring
    _ ≤ (G : ℝ) ^ 80 := hpow

/-- `Sheet.Placement` specialized to `Erdos137.Price.Past.Index m i₀ X Z` and `Past.old`,
discharging `width` and `count` automatically from `UpJetGridPast` bounds. -/
def sheet_placement_of_past {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M_cy : ℕ} [IsGalois ℚ E] [NeZero M_cy] {ζ : E} {hζ : IsPrimitiveRoot ζ M_cy} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D} (S : Sheet A G)
    (m : Mesh t) {N_grid : ℕ} (i₀ : Fin N_grid) (x : {j : Fin N_grid // i₀ < j} → ℝ)
    (w : Fin N_grid → ℝ) (hw : ∀ j, 0 < w j) (θ : ℝ)
    (hG : 4 ≤ G) (hN : N_grid ≤ G ^ 4)
    (hm : Fintype.card ((↥m.s ⊕ Unit) × Parts X Z) ≤ G)
    (ht : Real.log t ≤ (G : ℝ) / 2) (hu : ∀ j, w j ≤ (G : ℝ) / 2)
    (hκ : S.B.κ = Real.exp (-θ))
    (slot : ↥S.old → Past.Index m i₀ X Z)
    (hpart : ∀ i : ↥S.old, (slot i).2.2 = (S.key i).2.2)
    (hband : ∀ i : ↥S.old, S.core i = Past.old m i₀ x w hw (slot i))
    (hinj : ∀ (j : MarkIndex S.B.J I X Z) (k : Fin (batch G)) (i₁ i₂ : ↥S.old),
      S.key i₁.val = j → S.tier i₁.val = k →
      S.key i₂.val = j → S.tier i₂.val = k →
      slot i₁ = slot i₂ → i₁ = i₂)
    (hvol : ∀ (j : MarkIndex S.B.J I X Z) (k : Fin (batch G)),
      (∑ i ∈ (Finset.univ.filter (fun i : ↥S.old => S.key i.val = j)) with S.tier i.val = k,
        (S.core i).len) = S.B.old j.1 j.2.2) :
    S.Placement (Past.old m i₀ x w hw) (fun u => u.2.2) θ :=
  sheet_placement_of_grid S (Past.old m i₀ x w hw) (fun u => u.2.2) θ hκ slot hpart hband hinj hvol
    (past_sum_len_le m i₀ x w hw hG hN hm ht hu)
    (past_card_le m i₀ hG hN hm)

/-- `OldLayout` specialized to `Erdos137.Price.Past.Index m i₀ X Z` and `Past.old`. -/
def sheet_oldLayout_of_past {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M_cy N : ℕ} [IsGalois ℚ E] [IsTotallyComplex E] [NeZero M_cy]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M_cy} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D} {W : WindowPrice.System E}
    (S : Sheet A G) (g : S.Seed W N) (Y : Stage E S.fleet.work.env) (hY : Y.Flat)
    {Z₁ : Type} [Finite Z₁] [Nonempty Z₁] (A₁ : Env Z₁) (U₁ : Test E A₁) (hU₁ : U₁.Pure)
    (m : Mesh t) {N_grid : ℕ} (i₀ : Fin N_grid) (x : {j : Fin N_grid // i₀ < j} → ℝ)
    (w : Fin N_grid → ℝ) (hw : ∀ j, 0 < w j) (θ : ℝ)
    (hG : 4 ≤ G) (hN : N_grid ≤ G ^ 4)
    (hm : Fintype.card ((↥m.s ⊕ Unit) × Parts X Z) ≤ G)
    (ht : Real.log t ≤ (G : ℝ) / 2) (hu : ∀ j, w j ≤ (G : ℝ) / 2)
    (hκ : S.B.κ = Real.exp (-θ))
    (slot : ↥S.old → Past.Index m i₀ X Z)
    (hpart : ∀ i : ↥S.old, (slot i).2.2 = (S.key i).2.2)
    (hband : ∀ i : ↥S.old, S.core i = Past.old m i₀ x w hw (slot i))
    (hinj : ∀ (j : MarkIndex S.B.J I X Z) (k : Fin (batch G)) (i₁ i₂ : ↥S.old),
      S.key i₁.val = j → S.tier i₁.val = k →
      S.key i₂.val = j → S.tier i₂.val = k →
      slot i₁ = slot i₂ → i₁ = i₂)
    (hvol : ∀ (j : MarkIndex S.B.J I X Z) (k : Fin (batch G)),
      (∑ i ∈ (Finset.univ.filter (fun i : ↥S.old => S.key i.val = j)) with S.tier i.val = k,
        (S.core i).len) = S.B.old j.1 j.2.2) :
    OldLayout hζ V U fee D A (Past.old m i₀ x w hw) (fun u => u.2.2) θ
      (S.assemble g Y hY A₁ U₁ hU₁) :=
  S.layout g Y hY A₁ U₁ hU₁
    (sheet_placement_of_past S m i₀ x w hw θ hG hN hm ht hu hκ slot hpart hband hinj hvol)

/-- `Sheet.Placement` in the degenerate case `S.old = ∅` and `S.B.old = 0`. -/
def sheet_placement_of_empty_old {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M_cy : ℕ} [IsGalois ℚ E] [NeZero M_cy] {ζ : E} {hζ : IsPrimitiveRoot ζ M_cy} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D} (S : Sheet A G)
    {β : Type} (d : β → Band) (r' : β → Parts X Z) (θ : ℝ)
    (hκ : S.B.κ = Real.exp (-θ))
    (hempty : S.old = ∅)
    (hbold : ∀ j l, S.B.old j l = 0) :
    S.Placement d r' θ where
  time := hκ
  slot := fun i => False.elim ((Finset.notMem_empty i.val) (hempty ▸ i.property))
  part := fun i => False.elim ((Finset.notMem_empty i.val) (hempty ▸ i.property))
  band := fun i => False.elim ((Finset.notMem_empty i.val) (hempty ▸ i.property))
  volume := fun j k => by
    have _ : IsEmpty ↥S.old := ⟨fun i => (Finset.notMem_empty i.val) (hempty ▸ i.property)⟩
    simp [hbold]
  width := fun j => by
    rw [hbold, abs_zero]
    positivity
  count := fun j k => by
    have _ : IsEmpty ↥S.old := ⟨fun i => (Finset.notMem_empty i.val) (hempty ▸ i.property)⟩
    have h_univ : (Finset.univ : Finset ↥S.old) = ∅ := Finset.univ_eq_empty
    simp only [h_univ, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity

/-- `OldLayout` in the degenerate case `S.old = ∅` and `S.B.old = 0`. -/
def sheet_oldLayout_of_empty_old {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M_cy N : ℕ} [IsGalois ℚ E] [IsTotallyComplex E] [NeZero M_cy]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M_cy} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D} {W : WindowPrice.System E}
    (S : Sheet A G) (g : S.Seed W N) (Y : Stage E S.fleet.work.env) (hY : Y.Flat)
    {Z₁ : Type} [Finite Z₁] [Nonempty Z₁] (A₁ : Env Z₁) (U₁ : Test E A₁) (hU₁ : U₁.Pure)
    {β : Type} (d : β → Band) (r' : β → Parts X Z) (θ : ℝ)
    (hκ : S.B.κ = Real.exp (-θ))
    (hempty : S.old = ∅)
    (hbold : ∀ j l, S.B.old j l = 0) :
    OldLayout hζ V U fee D A d r' θ (S.assemble g Y hY A₁ U₁ hU₁) :=
  S.layout g Y hY A₁ U₁ hU₁ (sheet_placement_of_empty_old S d r' θ hκ hempty hbold)

end GridPlacement

/-! ### Part 3: `stageRun_budget_input_of_pi` (`StageRun.Budget`, `StageRun.Input`, `ReserveSteps`, `R₂`) -/

section StageRunBudget

/-- Domain-cardinality upper bound on `rawSize I f H`: `rawSize I f H ≤ I.mass * H * Real.log (Nat.card X)`. -/
theorem rawSize_le_log_domain_card {X M : Type} [Finite X] [Nonempty X]
    (I : Sector) (f : X → M) {H : ℝ} (hH : 0 ≤ H) :
    rawSize I f H ≤ I.mass * H * Real.log (Nat.card X) := by
  let _ := Fintype.ofFinite X
  unfold rawSize
  have hnc_pos : (0 : ℝ) < (Set.range f).ncard := by
    exact_mod_cast (Set.ncard_pos (Set.finite_range f)).mpr (Set.range_nonempty f)
  have hnc_le : (Set.range f).ncard ≤ Nat.card X := by
    have hrange : Set.range f = ((Finset.univ : Finset X).image f : Set M) := by
      ext y; simp
    rw [hrange, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
    exact Finset.card_image_le.trans Finset.card_univ.le
  have hlog : Real.log (Set.range f).ncard ≤ Real.log (Nat.card X) :=
    Real.log_le_log hnc_pos (by exact_mod_cast hnc_le)
  exact mul_le_mul_of_nonneg_left hlog (mul_nonneg I.mass_pos.le hH)

/-- Codomain-cardinality upper bound on `rawSize I f H`. -/
theorem rawSize_le_log_codomain_card {X M : Type} [Finite X] [Nonempty X]
    [Finite M] (I : Sector) (f : X → M) {H : ℝ} (hH : 0 ≤ H) :
    rawSize I f H ≤ I.mass * H * Real.log (Nat.card M) := by
  let _ := Fintype.ofFinite M
  unfold rawSize
  have hnc_pos : (0 : ℝ) < (Set.range f).ncard := by
    exact_mod_cast (Set.ncard_pos (Set.finite_range f)).mpr (Set.range_nonempty f)
  have hnc_le : (Set.range f).ncard ≤ Nat.card M := by
    rw [Nat.card_eq_fintype_card]
    exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (by simp)
  have hlog : Real.log (Set.range f).ncard ≤ Real.log (Nat.card M) :=
    Real.log_le_log hnc_pos (by exact_mod_cast hnc_le)
  exact mul_le_mul_of_nonneg_left hlog (mul_nonneg I.mass_pos.le hH)

/-- `Real.log (Nat.card (A × B)) = Real.log (Nat.card A) + Real.log (Nat.card B)`. -/
theorem log_natCard_prod (A B : Type) [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    Real.log (Nat.card (A × B)) = Real.log (Nat.card A) + Real.log (Nat.card B) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [Nat.card_prod]
  push_cast
  have hA : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos (α := A)
  have hB : (0 : ℝ) < Nat.card B := by exact_mod_cast Nat.card_pos (α := B)
  exact Real.log_mul hA.ne' hB.ne'

/-- `Real.log (Nat.card (∀ q : Q', X q)) = ∑ q : Q', Real.log (Nat.card (X q))`. -/
theorem log_natCard_pi {Q' : Type} [Fintype Q'] (X : Q' → Type)
    [∀ q, Finite (X q)] [∀ q, Nonempty (X q)] :
    Real.log (Nat.card (∀ q : Q', X q)) = ∑ q : Q', Real.log (Nat.card (X q)) := by
  have _ : ∀ q, Fintype (X q) := fun q => Fintype.ofFinite (X q)
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod]
  exact Real.log_prod fun q _ => (Nat.cast_pos.mpr (Fintype.card_pos (α := X q))).ne'

/-- Quantifier-independent `StageRun.Budget C` constructor bounding `rawSize` using domain
cardinalities `Nat.card u.p.signals.S` and `Nat.card u.Y₂`. Crucially `C` depends only on
`C_err`, `H_coeff`, `C₁`, and `C₂` (never on `ξ`, `ε'`, `C_kit`, `ε_kit`, or `G`). -/
def stageRun_budget_of_domain_cards {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {Z : Type} [Fintype Z]
    {top : Option (Whole m k) → ℝ} {R : ℝ}
    (u : StageRun W A o Z G N s top R) {C : ℝ}
    (hG : 1 ≤ (G : ℝ))
    (hs : u.p.s = ((G : ℝ) ^ 190)⁻¹)
    (hT : u.p.T = (G : ℝ) ^ 250)
    (hHfull : u.p.B.H = (G : ℝ) ^ 300)
    (hn : 0 ≤ u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err)
    {H H_coeff : ℝ} (hH : 0 ≤ H) (hH_coeff : H ≤ H_coeff * (G : ℝ) ^ 6) (hH110 : H ≤ (G : ℝ) ^ 110)
    (lo : ∀ j, u.d j ≤ H) (hi : ∀ j, u.d j + R ≤ H)
    {M₁ M₂ : Type} {I₁ I₂ : Sector}
    (hp₁ : I₁.mass = u.p.B.ω₀) (hp₂ : I₂.mass = u.p.B.ω₀)
    (f₁ : u.p.signals.S → M₁) (f₂ : u.Y₂ → M₂)
    (hf₁ : u.p.signals.env.Typed I₁ f₁) (hf₂ : u.A₂.Typed I₂ f₂)
    (F₁ : Z → M₁ → GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
      Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (F₂ : Z → M₂ → GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
      Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (rows : ∀ j, boardValues u.B j = F₁ j ∘ f₁) (letters : ∀ j, u.z j = F₂ j ∘ f₂)
    {C₁ C₂ C_err : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hHc : 0 ≤ H_coeff)
    (hlog₁ : Real.log (Nat.card u.p.signals.S) ≤
      Fintype.card u.p.B.J * (batch G : ℝ) * (C₁ * (G : ℝ) ^ 100))
    (hlog₂ : Real.log (Nat.card u.Y₂) ≤
      Fintype.card u.p.B.J * (batch G : ℝ) * (C₂ * (G : ℝ) ^ 100))
    (herr : u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err ≤ u.p.B.scale * (C_err * (G : ℝ) ^ 110))
    (hC : C_err + 2 * (H_coeff * C₁) + H_coeff * C₂ ≤ C) :
    u.Budget C where
  scaled := hs
  deep := hT
  full := hHfull
  nonneg := hn
  H := H
  height := hH
  limited := hH110
  floor := lo
  roof := hi
  M₁ := M₁
  M₂ := M₂
  I₁ := I₁
  I₂ := I₂
  f₁ := f₁
  f₂ := f₂
  hf₁ := hf₁
  hf₂ := hf₂
  F₁ := F₁
  F₂ := F₂
  rows := rows
  letters := letters
  raw := by
    have hω_pos : 0 < u.p.B.ω₀ := u.p.B.pos
    have hG106 : (G : ℝ) ^ 106 ≤ (G : ℝ) ^ 110 := pow_le_pow_right₀ hG (by decide)
    have hsc_nn : 0 ≤ u.p.B.scale := u.p.B.scale_pos.le
    have hraw₁ : rawSize I₁ f₁ H ≤ u.p.B.scale * ((H_coeff * C₁) * (G : ℝ) ^ 110) := by
      refine (rawSize_le_log_domain_card I₁ f₁ hH).trans ?_
      have hmul1 : I₁.mass * H * Real.log (Nat.card u.p.signals.S) ≤
          u.p.B.ω₀ * (H_coeff * (G : ℝ) ^ 6) *
            (Fintype.card u.p.B.J * (batch G : ℝ) * (C₁ * (G : ℝ) ^ 100)) := by
        rw [hp₁]
        have h1 : u.p.B.ω₀ * H ≤ u.p.B.ω₀ * (H_coeff * (G : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left hH_coeff hω_pos.le
        have hcard1 : (1 : ℝ) ≤ Nat.card u.p.signals.S := by
          exact_mod_cast Nat.card_pos (α := u.p.signals.S)
        exact mul_le_mul h1 hlog₁ (Real.log_nonneg hcard1)
          (mul_nonneg hω_pos.le (mul_nonneg hHc (by positivity)))
      have heq1 : u.p.B.ω₀ * (H_coeff * (G : ℝ) ^ 6) *
            (Fintype.card u.p.B.J * (batch G : ℝ) * (C₁ * (G : ℝ) ^ 100)) =
          u.p.B.scale * ((H_coeff * C₁) * (G : ℝ) ^ 106) := by
        rw [Signals.scale]; ring
      rw [heq1] at hmul1
      refine hmul1.trans (mul_le_mul_of_nonneg_left ?_ hsc_nn)
      exact mul_le_mul_of_nonneg_left hG106 (mul_nonneg hHc hC₁)
    have hraw₂ : rawSize I₂ f₂ H ≤ u.p.B.scale * ((H_coeff * C₂) * (G : ℝ) ^ 110) := by
      refine (rawSize_le_log_domain_card I₂ f₂ hH).trans ?_
      have hmul2 : I₂.mass * H * Real.log (Nat.card u.Y₂) ≤
          u.p.B.ω₀ * (H_coeff * (G : ℝ) ^ 6) *
            (Fintype.card u.p.B.J * (batch G : ℝ) * (C₂ * (G : ℝ) ^ 100)) := by
        rw [hp₂]
        have h2 : u.p.B.ω₀ * H ≤ u.p.B.ω₀ * (H_coeff * (G : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left hH_coeff hω_pos.le
        have hcard2 : (1 : ℝ) ≤ Nat.card u.Y₂ := by
          exact_mod_cast Nat.card_pos (α := u.Y₂)
        exact mul_le_mul h2 hlog₂ (Real.log_nonneg hcard2)
          (mul_nonneg hω_pos.le (mul_nonneg hHc (by positivity)))
      have heq2 : u.p.B.ω₀ * (H_coeff * (G : ℝ) ^ 6) *
            (Fintype.card u.p.B.J * (batch G : ℝ) * (C₂ * (G : ℝ) ^ 100)) =
          u.p.B.scale * ((H_coeff * C₂) * (G : ℝ) ^ 106) := by
        rw [Signals.scale]; ring
      rw [heq2] at hmul2
      refine hmul2.trans (mul_le_mul_of_nonneg_left ?_ hsc_nn)
      exact mul_le_mul_of_nonneg_left hG106 (mul_nonneg hHc hC₂)
    have hsum : u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err + 2 * rawSize I₁ f₁ H + rawSize I₂ f₂ H ≤
        u.p.B.scale * ((C_err + 2 * (H_coeff * C₁) + H_coeff * C₂) * (G : ℝ) ^ 110) := by
      have hlin : u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err + 2 * rawSize I₁ f₁ H + rawSize I₂ f₂ H ≤
          u.p.B.scale * (C_err * (G : ℝ) ^ 110) +
            2 * (u.p.B.scale * ((H_coeff * C₁) * (G : ℝ) ^ 110)) +
            u.p.B.scale * ((H_coeff * C₂) * (G : ℝ) ^ 110) := by
        linarith
      refine hlin.trans_eq ?_
      ring
    refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hsc_nn)
    exact mul_le_mul_of_nonneg_right hC (by positivity)

/-- Quantifier-independent `StageRun.Budget C` wrapper around `UpFinalStageRun.budget_of_raw_bounds`,
separating `herr` and the `G`-independent constant inequality `C_err + 2*(...) + (...) ≤ C`. -/
def stageRun_budget_of_raw_bounds {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {Z : Type} [Fintype Z]
    {top : Option (Whole m k) → ℝ} {R : ℝ}
    (u : StageRun W A o Z G N s top R) {C : ℝ}
    (hG : 1 ≤ (G : ℝ))
    (hs : u.p.s = ((G : ℝ) ^ 190)⁻¹)
    (hT : u.p.T = (G : ℝ) ^ 250)
    (hHfull : u.p.B.H = (G : ℝ) ^ 300)
    (hn : 0 ≤ u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err)
    {H : ℝ} (hH : 0 ≤ H) (hH6 : H ≤ 2 * (G : ℝ) ^ 6) (hH110 : H ≤ (G : ℝ) ^ 110)
    (lo : ∀ j, u.d j ≤ H) (hi : ∀ j, u.d j + R ≤ H)
    {L₁ L₂ J₁ J₂ : Type} [Fintype L₁] [Fintype L₂] [Fintype J₁] [Fintype J₂]
    {I₁ I₂ : Sector} (hp₁ : I₁.mass = u.p.B.ω₀) (hp₂ : I₂.mass = u.p.B.ω₀)
    (f₁ : u.p.signals.S → (L₁ → 𝓞 E)) (f₂ : u.Y₂ → (L₂ → 𝓞 E))
    (hf₁ : u.p.signals.env.Typed I₁ f₁) (hf₂ : u.A₂.Typed I₂ f₂)
    (F₁ : Z → (L₁ → 𝓞 E) → GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
      Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (F₂ : Z → (L₂ → 𝓞 E) → GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
      Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (rows : ∀ j, boardValues u.B j = F₁ j ∘ f₁) (letters : ∀ j, u.z j = F₂ j ∘ f₂)
    (b₁ : Module.Basis J₁ ℤ (𝓞 E)) (b₂ : Module.Basis J₂ ℤ (𝓞 E))
    {w₁ w₂ D₁ D₂ C₁ C₂ C_err : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hD₁ : w₁ ≤ D₁ * (G : ℝ) ^ 100) (hD₂ : w₂ ≤ D₂ * (G : ℝ) ^ 100)
    (hC₁ : (Fintype.card L₁ : ℝ) ≤ Fintype.card u.p.B.J * (batch G : ℝ) * C₁)
    (hC₂ : (Fintype.card L₂ : ℝ) ≤ Fintype.card u.p.B.J * (batch G : ℝ) * C₂)
    (hwt₁ : ∀ x l, Within b₁ w₁ (f₁ x l))
    (hwt₂ : ∀ x l, Within b₂ w₂ (f₂ x l))
    (herr : u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err ≤ u.p.B.scale * (C_err * (G : ℝ) ^ 110))
    (hC : C_err + 2 * (2 * C₁ * Fintype.card J₁ * (Real.log 3 + D₁)) +
      (2 * C₂ * Fintype.card J₂ * (Real.log 3 + D₂)) ≤ C) :
    u.Budget C :=
  budget_of_raw_bounds u hG hs hT hHfull hn hH hH6 hH110 lo hi hp₁ hp₂
    f₁ f₂ hf₁ hf₂ F₁ F₂ rows letters b₁ b₂ hw₁ hw₂ hD₁ hD₂ hC₁ hC₂ hwt₁ hwt₂ <| by
    have hsc_nn : 0 ≤ u.p.B.scale := u.p.B.scale_pos.le
    have hG106 : (G : ℝ) ^ 106 ≤ (G : ℝ) ^ 110 := pow_le_pow_right₀ hG (by decide)
    have hC₁_nn : 0 ≤ C₁ := by
      have : (0 : ℝ) ≤ Fintype.card u.p.B.J * (batch G : ℝ) * C₁ :=
        (Nat.cast_nonneg _).trans hC₁
      have hpos : 0 < (Fintype.card u.p.B.J : ℝ) * (batch G : ℝ) :=
        mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast Calendar.batch_pos G)
      exact (mul_nonneg_iff_of_pos_left hpos).mp this
    have hC₂_nn : 0 ≤ C₂ := by
      have : (0 : ℝ) ≤ Fintype.card u.p.B.J * (batch G : ℝ) * C₂ :=
        (Nat.cast_nonneg _).trans hC₂
      have hpos : 0 < (Fintype.card u.p.B.J : ℝ) * (batch G : ℝ) :=
        mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast Calendar.batch_pos G)
      exact (mul_nonneg_iff_of_pos_left hpos).mp this
    have hlog3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
    have hD₁_nn : 0 ≤ D₁ := by
      by_contra hlt
      have hneg : D₁ < 0 := lt_of_not_ge hlt
      have : D₁ * (G : ℝ) ^ 100 < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
      linarith
    have hD₂_nn : 0 ≤ D₂ := by
      by_contra hlt
      have hneg : D₂ < 0 := lt_of_not_ge hlt
      have : D₂ * (G : ℝ) ^ 100 < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
      linarith
    have hcoef_nn : 0 ≤ 2 * (2 * C₁ * Fintype.card J₁ * (Real.log 3 + D₁)) +
        (2 * C₂ * Fintype.card J₂ * (Real.log 3 + D₂)) := by positivity
    have h106 : 2 * (2 * C₁ * Fintype.card J₁ * (Real.log 3 + D₁)) * (G : ℝ) ^ 106 +
          (2 * C₂ * Fintype.card J₂ * (Real.log 3 + D₂)) * (G : ℝ) ^ 106 ≤
        (2 * (2 * C₁ * Fintype.card J₁ * (Real.log 3 + D₁)) +
          (2 * C₂ * Fintype.card J₂ * (Real.log 3 + D₂))) * (G : ℝ) ^ 110 := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left hG106 hcoef_nn
    calc u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err +
          u.p.B.scale * (2 * (2 * C₁ * Fintype.card J₁ * (Real.log 3 + D₁)) * (G : ℝ) ^ 106 +
            (2 * C₂ * Fintype.card J₂ * (Real.log 3 + D₂)) * (G : ℝ) ^ 106)
        ≤ u.p.B.scale * (C_err * (G : ℝ) ^ 110) +
            u.p.B.scale * ((2 * (2 * C₁ * Fintype.card J₁ * (Real.log 3 + D₁)) +
              (2 * C₂ * Fintype.card J₂ * (Real.log 3 + D₂))) * (G : ℝ) ^ 110) :=
          add_le_add herr (mul_le_mul_of_nonneg_left h106 hsc_nn)
      _ = u.p.B.scale * ((C_err + 2 * (2 * C₁ * Fintype.card J₁ * (Real.log 3 + D₁)) +
            (2 * C₂ * Fintype.card J₂ * (Real.log 3 + D₂))) * (G : ℝ) ^ 110) := by ring
      _ ≤ u.p.B.scale * (C * (G : ℝ) ^ 110) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by positivity)) hsc_nn

/-- Direct `StageRun.Budget C` constructor from pre-normalized `rawSize` bounds. -/
def stageRun_budget_of_rawSize_bounds {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {Z : Type} [Fintype Z]
    {top : Option (Whole m k) → ℝ} {R : ℝ}
    (u : StageRun W A o Z G N s top R) {C : ℝ}
    (hs : u.p.s = ((G : ℝ) ^ 190)⁻¹)
    (hT : u.p.T = (G : ℝ) ^ 250)
    (hHfull : u.p.B.H = (G : ℝ) ^ 300)
    (hn : 0 ≤ u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err)
    {H : ℝ} (hH : 0 ≤ H) (hH110 : H ≤ (G : ℝ) ^ 110)
    (lo : ∀ j, u.d j ≤ H) (hi : ∀ j, u.d j + R ≤ H)
    {M₁ M₂ : Type} {I₁ I₂ : Sector}
    (f₁ : u.p.signals.S → M₁) (f₂ : u.Y₂ → M₂)
    (hf₁ : u.p.signals.env.Typed I₁ f₁) (hf₂ : u.A₂.Typed I₂ f₂)
    (F₁ : Z → M₁ → GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
      Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (F₂ : Z → M₂ → GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
      Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (rows : ∀ j, boardValues u.B j = F₁ j ∘ f₁) (letters : ∀ j, u.z j = F₂ j ∘ f₂)
    {B₁ B₂ C_err : ℝ}
    (hraw₁ : rawSize I₁ f₁ H ≤ u.p.B.scale * (B₁ * (G : ℝ) ^ 110))
    (hraw₂ : rawSize I₂ f₂ H ≤ u.p.B.scale * (B₂ * (G : ℝ) ^ 110))
    (herr : u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err ≤ u.p.B.scale * (C_err * (G : ℝ) ^ 110))
    (hC : C_err + 2 * B₁ + B₂ ≤ C) :
    u.Budget C where
  scaled := hs
  deep := hT
  full := hHfull
  nonneg := hn
  H := H
  height := hH
  limited := hH110
  floor := lo
  roof := hi
  M₁ := M₁
  M₂ := M₂
  I₁ := I₁
  I₂ := I₂
  f₁ := f₁
  f₂ := f₂
  hf₁ := hf₁
  hf₂ := hf₂
  F₁ := F₁
  F₂ := F₂
  rows := rows
  letters := letters
  raw := by
    have hsc_nn : 0 ≤ u.p.B.scale := u.p.B.scale_pos.le
    calc u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err + 2 * rawSize I₁ f₁ H + rawSize I₂ f₂ H
        ≤ u.p.B.scale * (C_err * (G : ℝ) ^ 110) + 2 * (u.p.B.scale * (B₁ * (G : ℝ) ^ 110)) +
            u.p.B.scale * (B₂ * (G : ℝ) ^ 110) := by linarith
      _ = u.p.B.scale * ((C_err + 2 * B₁ + B₂) * (G : ℝ) ^ 110) := by ring
      _ ≤ u.p.B.scale * (C * (G : ℝ) ^ 110) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hC (pow_nonneg (Nat.cast_nonneg G) 110)) hsc_nn

end StageRunBudget

section StageRunInput

/-- Pulling a `Read.tap` along a local map `g : Y → X` (`B.Local A g`) is bounded by `comap` of
the `Read.tap` on `A`. -/
theorem read_tap_pull_le {K X Y β : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {g : Y → X} (hg : B.Local A g)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (d : ℝ) (f : X → β) :
    (Read.tap (Cone.up d) (fun _ (y : Y) => f (g y)) : Read L.series (fun _ => B)) ≤
      (Read.tap (Cone.up d) (fun _ => f) : Read L.series (fun _ => A)).comap
        (fun _ => g) := by
  refine Read.le_iff.mpr fun W y hy => ?_
  obtain ⟨ha, h1⟩ := (World.sees_comap (Filter.Eventually.of_forall fun _ => hg)).mp hy
  exact World.sees_tap.mpr ⟨ha, (World.sees_tap.mp h1).2⟩

/-- `testPi` of `tray` taps over `q : Q'` covers `Read.tap (up T)` for the combined coordinate-wise
`modO m` map on `Env.pi A_q`. -/
theorem read_tap_pi_le_testPi_tray {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {Y_q : Q' → Type} [∀ q, Finite (Y_q q)] [∀ q, Nonempty (Y_q q)]
    {A_q : ∀ q, Env (Y_q q)} {n_q : Q' → ℕ} {J_q : Q' → Sector}
    {x_q : ∀ q, Y_q q → Fin (n_q q) → 𝓞 K}
    (hx_q : ∀ q, (A_q q).Typed (J_q q) (x_q q))
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {m : ℕ} [NeZero m] (T : ℝ) :
    (Read.tap (Cone.up T)
        (fun _ (y : ∀ q, Y_q q) (p : Σ q : Q', Fin (n_q q)) => modO m (x_q p.1 (y p.1) p.2)) :
        Read L.series (fun _ => Env.pi A_q)) ≤
      (testPi (fun q => tray (hx_q q) m T)).read L := by
  refine Read.le_iff.mpr fun W z hz => ?_
  have hassigns : W.Assigns (fun _ => Env.pi A_q) z := hz.assigns
  have hz' : ∀ q : Q', W.Sees ((tray (hx_q q) m T).read L) (fun i w => (z i w) q) := by
    intro q
    have htest : (testPi (fun q' => tray (hx_q q') m T)).read L =
        Finset.univ.sup fun q' => ((tray (hx_q q') m T).read L).comap
          (fun _ (x : ∀ i, Y_q i) => x q') := by
      unfold testPi
      rw [Test.read_sum]
      refine Finset.sup_congr rfl fun q' _ => ?_
      rw [Test.read_pull]
    rw [htest] at hz
    exact ((World.sees_comap (Filter.Eventually.of_forall fun _ => localPi A_q q)).mp
      ((World.sees_finset_sup.mp hz).2 q (Finset.mem_univ q))).2
  refine World.sees_tap.mpr ⟨hassigns, World.at_pi.mpr fun p => ?_⟩
  have htr := sees_tray (hx_q p.1) (hz' p.1) p.2
  exact htr.at_mod htr.typed

/-- Construct `StageRun.Input` from `UpFinalOpenVar.varFirst` (`varGlobal r a₀ b₀` residue coding)
whenever `u.p.U₁.read` covers `Read.tap (up u.p.T) (fun _ => varAll r Q' a₀ b₀ ∘ val₁)`. -/
def stageRun_input_of_varFirst {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {Z : Type} [Fintype Z]
    {top : Option (Whole m k) → ℝ} {R : ℝ}
    (u : StageRun W A o Z G N s top R) [NeZero s]
    {Q' : Type} [Fintype Q']
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E} {J₀ : Type} [Fintype J₀]
    {Z₀ n_kit d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r : Pool.Kit T_kit v_kit J₀ Z₀ n_kit d_kit C_kit ε_kit)
    (a₀ b₀ : Q' → ℕ)
    (hm_div : ∀ q (j : Fin n_kit), s ∣ varUMod r a₀ b₀ q j)
    (val₁ : u.p.Y₁ → (Q' → Shadow.Vec E n_kit))
    (htap : ∀ (v : FinPlace E) (L₀ : ScaledModel v u.p.signals.κ),
      Read.tap (Cone.up u.p.T) (fun _ => varAll r Q' a₀ b₀ ∘ val₁) ≤ u.p.U₁.read L₀)
    (hside : ∀ x y : u.p.signals.S,
      (∀ q (j : Fin n_kit), modO s (val₁ x.2 q j) = modO s (val₁ y.2 q j)) →
      ∀ (j : Z) (l : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
        Coordinates (2 * N) (Whole m k)),
        (∀ i, l ≠ .inl (.inl i)) →
        modO s (boardValues u.B j x l) = modO s (boardValues u.B j y l)) :
    u.Input :=
  let _ := varGlobal_finite r a₀ b₀
  { Q := varGlobal r a₀ b₀
    fin := inferInstance
    code := varAll r Q' a₀ b₀ ∘ val₁
    const := by
      intro x y hx hy j l
      by_cases hl : ∃ i, l = .inl (.inl i)
      · obtain ⟨i, rfl⟩ := hl
        exact u.main_mod x y hx j i
      · refine hside x y (fun q j' => ?_) j l (not_exists.mp hl)
        obtain ⟨φ, _, hφ_eq⟩ := varFirst r a₀ b₀ hm_div
        have h1 := congrFun (congrArg φ hy) (q, j')
        simpa only [Function.comp_apply, hφ_eq, Prior.flat] using h1
    tap := htap }

/-- Corollary of `stageRun_input_of_varFirst` where `htap` is discharged from a 0-modulus
`Prior.tray` inside `u.p.U₁`. -/
def stageRun_input_of_varFirst_tray {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {Z : Type} [Fintype Z]
    {top : Option (Whole m k) → ℝ} {R : ℝ}
    (u : StageRun W A o Z G N s top R) [NeZero s]
    {Q' : Type} [Fintype Q']
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E} {J₀ : Type} [Fintype J₀]
    {Z₀ n_kit d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r : Pool.Kit T_kit v_kit J₀ Z₀ n_kit d_kit C_kit ε_kit)
    (a₀ b₀ : Q' → ℕ)
    (hm_div : ∀ q (j : Fin n_kit), s ∣ varUMod r a₀ b₀ q j)
    {J_tr : Sector} (val₁ : u.p.Y₁ → (Q' × Fin n_kit → 𝓞 E))
    (ha₁ : u.p.A₁.Typed J_tr val₁)
    (htray : ∀ (v : FinPlace E) (L₀ : ScaledModel v u.p.signals.κ),
      (tray ha₁ 0 u.p.T).read L₀ ≤ u.p.U₁.read L₀)
    (hside : ∀ x y : u.p.signals.S,
      (∀ q (j : Fin n_kit), modO s (val₁ x.2 (q, j)) = modO s (val₁ y.2 (q, j))) →
      ∀ (j : Z) (l : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
        Coordinates (2 * N) (Whole m k)),
        (∀ i, l ≠ .inl (.inl i)) →
        modO s (boardValues u.B j x l) = modO s (boardValues u.B j y l)) :
    u.Input :=
  let unflat : (Q' × Fin n_kit → 𝓞 E) → (Q' → Shadow.Vec E n_kit) := fun f q j => f (q, j)
  stageRun_input_of_varFirst u r a₀ b₀ hm_div (unflat ∘ val₁)
    (fun v L₀ => (Prior.literal_le ha₁ (varAll r Q' a₀ b₀ ∘ unflat)).trans (htray v L₀))
    hside

/-- Single-coordinate `StageRun.Input` constructor via `r.ctx.first`. -/
def stageRun_input_of_ctx_first {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {Z : Type} [Fintype Z]
    {top : Option (Whole m k) → ℝ} {R : ℝ}
    (u : StageRun W A o Z G N s top R) [NeZero s]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E} {J₀ : Type} [Fintype J₀]
    {Z₀ n_kit d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r : Pool.Kit T_kit v_kit J₀ Z₀ n_kit d_kit C_kit ε_kit)
    (ext : Pool.Places T_kit → ℕ) (width : Fin n_kit → ℕ)
    (hmod : r.ctx.Moduli ext width) (hm_div : ∀ j : Fin n_kit, s ∣ width j)
    (val₁ : u.p.Y₁ → Shadow.Vec E n_kit)
    (htap : ∀ (v : FinPlace E) (L₀ : ScaledModel v u.p.signals.κ),
      Read.tap (Cone.up u.p.T) (fun _ => r.ctx.reduce r.hn ext ∘ val₁) ≤ u.p.U₁.read L₀)
    (hside : ∀ x y : u.p.signals.S,
      (∀ j : Fin n_kit, modO s (val₁ x.2 j) = modO s (val₁ y.2 j)) →
      ∀ (j : Z) (l : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
        Coordinates (2 * N) (Whole m k)),
        (∀ i, l ≠ .inl (.inl i)) →
        modO s (boardValues u.B j x l) = modO s (boardValues u.B j y l)) :
    u.Input :=
  have _ : Finite (r.ctx.Global r.hn ext) := r.ctx.finite r.hn ext
  { Q := r.ctx.Global r.hn ext
    fin := inferInstance
    code := r.ctx.reduce r.hn ext ∘ val₁
    const := by
      intro x y hx hy j l
      by_cases hl : ∃ i, l = .inl (.inl i)
      · obtain ⟨i, rfl⟩ := hl
        exact u.main_mod x y hx j i
      · refine hside x y (fun j' => ?_) j l (not_exists.mp hl)
        obtain ⟨φ, _, hφ_eq⟩ := r.ctx.first r.hn ext hmod hm_div PUnit.{1}
        have h1 : φ (fun _ => r.ctx.reduce r.hn ext (val₁ x.2)) (PUnit.unit, j') =
            φ (fun _ => r.ctx.reduce r.hn ext (val₁ y.2)) (PUnit.unit, j') :=
          congrFun (congrArg φ (funext fun _ => hy)) (PUnit.unit, j')
        have heq_x : r.ctx.all r.hn ext PUnit.{1} (fun _ => val₁ x.2) =
            fun _ => r.ctx.reduce r.hn ext (val₁ x.2) := rfl
        have heq_y : r.ctx.all r.hn ext PUnit.{1} (fun _ => val₁ y.2) =
            fun _ => r.ctx.reduce r.hn ext (val₁ y.2) := rfl
        rw [← heq_x, ← heq_y, hφ_eq, hφ_eq] at h1
        exact h1
    tap := htap }

/-- `StageRun.Input` constructor via a local projection `proj : u.p.Y₁ → ∀ q : Q', Y_q q`
onto `Env.pi A_q`, covered by `(testPi (fun q => tray (hx_q q) s u.p.T)).pull hproj`. -/
def stageRun_input_of_pi_tray {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {Z : Type} [Fintype Z]
    {top : Option (Whole m k) → ℝ} {R : ℝ}
    {Q' : Type} [Fintype Q'] {Y_q : Q' → Type} [∀ q, Finite (Y_q q)] [∀ q, Nonempty (Y_q q)]
    {A_q : ∀ q, Env (Y_q q)}
    (u : StageRun W A o Z G N s top R) [NeZero s]
    (proj : u.p.Y₁ → ∀ q : Q', Y_q q)
    (hproj : u.p.A₁.Local (Env.pi A_q) proj)
    {n_q : Q' → ℕ} {J_q : Q' → Sector}
    (x_q : ∀ q, Y_q q → Fin (n_q q) → 𝓞 E)
    (hx_q : ∀ q, (A_q q).Typed (J_q q) (x_q q))
    (htray : ∀ (v : FinPlace E) (L₀ : ScaledModel v u.p.signals.κ),
      ((testPi (fun q => tray (hx_q q) s u.p.T)).pull hproj).read L₀ ≤ u.p.U₁.read L₀)
    (hside : ∀ x y : u.p.signals.S,
      (∀ (q : Q') (j' : Fin (n_q q)),
        modO s (x_q q (proj x.2 q) j') = modO s (x_q q (proj y.2 q) j')) →
      ∀ (j : Z) (l : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
        Coordinates (2 * N) (Whole m k)),
        (∀ i, l ≠ .inl (.inl i)) →
        modO s (boardValues u.B j x l) = modO s (boardValues u.B j y l)) :
    u.Input :=
  { Q := ∀ p : Σ q : Q', Fin (n_q q), ModO E s
    fin := inferInstance
    code := fun y p => modO s (x_q p.1 (proj y p.1) p.2)
    const := by
      intro x y hx hy j l
      by_cases hl : ∃ i, l = .inl (.inl i)
      · obtain ⟨i, rfl⟩ := hl
        exact u.main_mod x y hx j i
      · refine hside x y (fun q j' => ?_) j l (not_exists.mp hl)
        exact congrFun hy ⟨q, j'⟩
    tap := fun v L₀ => by
      refine le_trans ?_ (htray v L₀)
      rw [Test.read_pull]
      refine (read_tap_pull_le hproj L₀ u.p.T
        (fun (y : ∀ q, Y_q q) (p : Σ q : Q', Fin (n_q q)) =>
          modO s (x_q p.1 (y p.1) p.2))).trans ?_
      refine Read.le_iff.mpr fun W z hz => ?_
      obtain ⟨ha, h1⟩ := (World.sees_comap (Filter.Eventually.of_forall fun _ => hproj)).mp hz
      exact (World.sees_comap (Filter.Eventually.of_forall fun _ => hproj)).mpr
        ⟨ha, Read.le_iff.mp (read_tap_pi_le_testPi_tray hx_q L₀ u.p.T) W _ h1⟩ }

end StageRunInput

section ReserveAndR2Helpers

/-- Raw (`M r`-free) `s`-modular tap on `u.A₂` over `(u_b, q', l)`, paired with `u.base` to form `R₂`. -/
def reserveRawTap {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M G s d_w b_s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {top : Option (Whole m k) → ℝ} {R : ℝ}
    {p_idx : Fin G} {t_idx : Fin d_w}
    (u : StageRun W A o (Fin b_s × OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx) G N s top R)
    (c₀ : Fin b_s → Cut)
    (raw : Fin b_s → OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx →
      (GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
        Coordinates (2 * N) (Whole m k)) → u.Y₂ → 𝓞 E)
    (hraw : ∀ u_b q' l, u.A₂.Typed (c₀ u_b).I (fun y => raw u_b q' l y)) :
    Test E u.A₂ :=
  ∑ u_b : Fin b_s, ∑ q' : OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx,
    ∑ l : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
        Coordinates (2 * N) (Whole m k),
      Test.tap ⟨c₀ u_b, fun y => raw u_b q' l y, hraw u_b q' l, s⟩ u.p.T

/-- `R₂ := u.base + reserveRawTap ...`, free of `basal` and free of `M r (r ≠ p_idx)`. -/
def reserveNoBasal {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M G s d_w b_s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {top : Option (Whole m k) → ℝ} {R : ℝ}
    {p_idx : Fin G} {t_idx : Fin d_w}
    (u : StageRun W A o (Fin b_s × OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx) G N s top R)
    (c₀ : Fin b_s → Cut)
    (raw : Fin b_s → OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx →
      (GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
        Coordinates (2 * N) (Whole m k)) → u.Y₂ → 𝓞 E)
    (hraw : ∀ u_b q' l, u.A₂.Typed (c₀ u_b).I (fun y => raw u_b q' l y)) :
    Test E u.A₂ :=
  u.base + reserveRawTap u c₀ raw hraw

theorem reserveRawTap_pure {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M G s d_w b_s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {top : Option (Whole m k) → ℝ} {R : ℝ}
    {p_idx : Fin G} {t_idx : Fin d_w}
    (u : StageRun W A o (Fin b_s × OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx) G N s top R)
    (c₀ : Fin b_s → Cut)
    (raw : Fin b_s → OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx →
      (GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
        Coordinates (2 * N) (Whole m k)) → u.Y₂ → 𝓞 E)
    (hraw : ∀ u_b q' l, u.A₂.Typed (c₀ u_b).I (fun y => raw u_b q' l y)) :
    (reserveRawTap u c₀ raw hraw).Pure := by
  unfold reserveRawTap
  refine Finset.sum_induction _ (fun t : Test E u.A₂ => t.Pure)
    (fun _ _ h₁ h₂ => (Test.all_add ..).mpr ⟨h₁, h₂⟩) (by simp [Test.Pure]) fun _ _ => ?_
  refine Finset.sum_induction _ (fun t : Test E u.A₂ => t.Pure)
    (fun _ _ h₁ h₂ => (Test.all_add ..).mpr ⟨h₁, h₂⟩) (by simp [Test.Pure]) fun _ _ => ?_
  refine Finset.sum_induction _ (fun t : Test E u.A₂ => t.Pure)
    (fun _ _ h₁ h₂ => (Test.all_add ..).mpr ⟨h₁, h₂⟩) (by simp [Test.Pure]) fun _ _ => ?_
  simp [Test.Pure, Test.tap]

theorem reserveNoBasal_pure {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M G s d_w b_s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {top : Option (Whole m k) → ℝ} {R : ℝ}
    {p_idx : Fin G} {t_idx : Fin d_w}
    (u : StageRun W A o (Fin b_s × OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx) G N s top R)
    (c₀ : Fin b_s → Cut)
    (raw : Fin b_s → OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx →
      (GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
        Coordinates (2 * N) (Whole m k)) → u.Y₂ → 𝓞 E)
    (hraw : ∀ u_b q' l, u.A₂.Typed (c₀ u_b).I (fun y => raw u_b q' l y)) :
    (reserveNoBasal u c₀ raw hraw).Pure :=
  (Test.all_add ..).mpr ⟨u.pure, reserveRawTap_pure u c₀ raw hraw⟩

theorem reserveRawTap_read_eq_stamp_sum {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M_cy G s d_w b_s : ℕ} [NeZero M_cy] {ζ : E} {hζ : IsPrimitiveRoot ζ M_cy} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {top : Option (Whole m k) → ℝ} {R : ℝ}
    {p_idx : Fin G} {t_idx : Fin d_w}
    (u : StageRun W A o (Fin b_s × OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx) G N s top R)
    (M : Fin G → Matrix (Fin d_w) (Fin d_w) (𝓞 E))
    (hM : ∀ r : Fin G, r ≠ p_idx → IsUnit (M r))
    (c₀ : Fin b_s → Cut) (hc₀ : ∀ i, u.B.c i = c₀ i.1)
    (raw : Fin b_s → OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx →
      (GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
        Coordinates (2 * N) (Whole m k)) → u.Y₂ → 𝓞 E)
    (hraw : ∀ u_b q' l, u.A₂.Typed (c₀ u_b).I (fun y => raw u_b q' l y))
    (heq : ∀ u_b g y l,
      u.z (u_b, g) y l =
        ∑ q' : OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx,
          (∏ r ∈ (Finset.univ : Finset (Fin G)).erase p_idx, M r (g.val r) (q'.val r)) *
            raw u_b q' l y)
    {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) :
    (reserveRawTap u c₀ raw hraw).read L =
      (∑ i : Fin b_s × OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx,
        stamp (u.hz i) u.p.T s).read L := by
  let _ := u.finY₂
  let _ := u.neY₂
  have hz' : ∀ i : Fin b_s × OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx,
      u.A₂.Typed (c₀ i.1).I (u.z i) := fun i => (hc₀ i) ▸ u.hz i
  have hmod := mod_res_read_eq_stamp_of_isUnit M hM c₀ raw hraw hz' heq s u.p.T L
  change (reserveRawTap u c₀ raw hraw).read L = _ at hmod
  rw [hmod, Test.read_sum, Test.read_sum]
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [stamp, Test.read_sum, Test.read_tap]
  refine Finset.sup_congr rfl fun l _ => ?_
  have htap :
      Test.tap ⟨c₀ i.1, fun x => u.z i x l, (hz' i).post fun r => r l, s⟩ u.p.T =
        Test.tap ⟨u.B.c i, fun x => u.z i x l, (u.hz i).post fun r => r l, s⟩ u.p.T :=
    congrArg (fun tp => Test.tap tp u.p.T) (Tap.ext (hc₀ i).symm rfl rfl)
  rw [← Test.read_tap, ← Test.read_tap, htap]

/-- Discharges the `hR₂` hypothesis of `UpFinalStageNoBasal.stageRun_atTime_of_split_fit_noBasal`
from `reserveNoBasal` + `mod_res_read_eq_stamp_of_isUnit`. -/
theorem reserveNoBasal_add_basal_read_eq {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M_cy G s d_w b_s : ℕ} [NeZero M_cy] {ζ : E} {hζ : IsPrimitiveRoot ζ M_cy} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {top : Option (Whole m k) → ℝ} {R : ℝ}
    {p_idx : Fin G} {t_idx : Fin d_w}
    (u : StageRun W A o (Fin b_s × OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx) G N s top R)
    (M : Fin G → Matrix (Fin d_w) (Fin d_w) (𝓞 E))
    (hM : ∀ r : Fin G, r ≠ p_idx → IsUnit (M r))
    (c₀ : Fin b_s → Cut) (hc₀ : ∀ i, u.B.c i = c₀ i.1)
    (raw : Fin b_s → OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx →
      (GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
        Coordinates (2 * N) (Whole m k)) → u.Y₂ → 𝓞 E)
    (hraw : ∀ u_b q' l, u.A₂.Typed (c₀ u_b).I (fun y => raw u_b q' l y))
    (heq : ∀ u_b g y l,
      u.z (u_b, g) y l =
        ∑ q' : OtherWords (m := fun _ : Fin G => d_w) p_idx t_idx,
          (∏ r ∈ (Finset.univ : Finset (Fin G)).erase p_idx, M r (g.val r) (q'.val r)) *
            raw u_b q' l y)
    {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) :
    (reserveNoBasal u c₀ raw hraw + basal u.hz u.d).read L = u.reserve.read L := by
  let _ := u.finY₂
  let _ := u.neY₂
  have hraw_eq := reserveRawTap_read_eq_stamp_sum u M hM c₀ hc₀ raw hraw heq L
  unfold reserveNoBasal StageRun.reserve footing basal
  rw [Test.read_add, Test.read_add, Test.read_add, Test.read_add, hraw_eq]
  ac_rfl

/-- `prefixGap` depends on `T₂` only through `.read` on `ScaledModel` (when `0 < κ`). -/
theorem prefixGap_congr_read {E X : Type} [Field E] [NumberField E]
    [Finite X] [Nonempty X] {A : Env X}
    (W : WindowPrice.System E) (v : FinPlace E) {κ scale : ℝ} (hk : 0 < κ)
    {T₂ T₂' : Test E A}
    (hT : ∀ (v' : FinPlace E) (κ' : ℝ) (L : ScaledModel v' κ'), T₂.read L = T₂'.read L)
    {J β : Type} [Fintype J] [Fintype β] {c : J → Cut} {z : J → X → β → 𝓞 E}
    (hz : ∀ j, A.Typed (c j).I (z j)) (d₀ : J → ℝ) (H : ℝ) (s N₁ : ℕ) :
    prefixGap W v κ scale T₂ hz d₀ H s N₁ = prefixGap W v κ scale T₂' hz d₀ H s N₁ := by
  unfold prefixGap
  have hC : W.C.cost T₂ = W.C.cost T₂' := W.C_transfer.cost_congr (hT W.v₀ 0)
  have hW : (W.W v κ).cost T₂ = (W.W v κ).cost T₂' := (W.W_transfer v hk).cost_congr (hT v κ)
  have hW_adv : (W.W v κ).cost (T₂ + ∑ j, stamp (hz j) H N₁) =
      (W.W v κ).cost (T₂' + ∑ j, stamp (hz j) H N₁) := by
    refine (W.W_transfer v hk).cost_congr fun L => ?_
    rw [Test.read_add, Test.read_add, hT v κ L]
  rw [hC, hW, hW_adv]

/-- Clean `ReserveSteps` + gap-equality package from `UpFinalStageRun.mkReserveSteps`,
automatically discharging `res.gap j v = (u j).gap (b (j.val + res.a)) v` whenever
`u j` has matching `p.signals = S`, `c`, `z`, `d`, `p.T`, and `(res.T j).read = (u j).reserve.read`. -/
theorem mkReserveSteps_of_stageRun_gap_eq {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M_cy G : ℕ} [NeZero M_cy] {ζ : E} {hζ : IsPrimitiveRoot ζ M_cy} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {Z : Type} [Fintype Z]
    {top : Option (Whole m k) → ℝ} {R : ℝ}
    {τ : ℕ} {b : ℕ → ℕ}
    (T : Finset (FinPlace E))
    (S : Signals (Whole m k) E X Y G)
    (u : ∀ j : Fin (τ + 1), StageRun W A o Z G N (b j) top R)
    {Y₂ : Type} [Finite Y₂] [Nonempty Y₂] {A₂ : Env Y₂}
    (res_base : Test E A₂) (h_base_pure : res_base.Pure)
    (c_res : Z → Cut) (z_res : Z → Y₂ →
      (GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) ⊕
        Coordinates (2 * N) (Whole m k)) → 𝓞 E)
    (hz_res : ∀ j, A₂.Typed (c_res j).I (z_res j))
    (d_res : Z → ℝ) (H_res : ℝ)
    (a_step : ℕ) (ha_step : a_step ≤ τ + 1)
    (hdvd : ∀ i, b i ∣ b (i + a_step))
    {P_tr : Type} [Fintype P_tr] [Nonempty P_tr]
    (p_tr : ℕ → P_tr → ℝ) (d_tr : P_tr → ℝ) (base_tr D_res τ_fee ξ : ℝ)
    (hp_tr : ∀ s' m' i, p_tr s' i - p_tr m' i = Module.finrank ℚ E * (Real.log m' - Real.log s'))
    (hm_res : (∑ j, (c_res j).J.mass) = S.scale)
    (hd_tr : (∑ j, (c_res j).J.mass * d_res j) = S.scale * (𝔼 i, d_tr i))
    (hδ : ∀ i < τ + 1 + a_step,
      |residualCost W res_base hz_res d_res H_res p_tr d_tr base_tr S.scale (b i)| ≤ D_res)
    (hf : S.κ * res_base.fee ≤ τ_fee * S.scale)
    (he : 2 * a_step * ((∑ v ∈ T, v.place.weight) * D_res) / ((τ + 1 : ℕ) : ℝ) + τ_fee ≤ ξ)
    (hgap : ∀ (j : Fin (τ + 1)) (v : FinPlace E),
      prefixGap W v S.κ S.scale (res_base + footing hz_res d_res H_res (b j)) hz_res d_res H_res
        (b j) (b (j.val + a_step)) = (u j).gap (b (j.val + a_step)) v) :
    ∃ res : ReserveSteps W τ T S.κ S.scale ξ b,
      res.a = a_step ∧
      ∀ (j : Fin (τ + 1)) (v : FinPlace E), res.gap j v = (u j).gap (b (j.val + res.a)) v :=
  ⟨mkReserveSteps T S res_base h_base_pure c_res z_res hz_res d_res H_res
    a_step ha_step hdvd p_tr d_tr base_tr D_res τ_fee ξ
    hp_tr hm_res hd_tr hδ hf he,
   rfl,
   mkReserveSteps_gap_eq T S u res_base h_base_pure c_res z_res hz_res d_res H_res
    a_step ha_step hdvd p_tr d_tr base_tr D_res τ_fee ξ
    hp_tr hm_res hd_tr hδ hf he hgap⟩

/-- Direct `ReserveSteps` + exact `res.gap = u.gap` constructor when `u j = S.stage (seed j) ... B ...`
shares a single `Sheet.SharedBoard`. -/
def reserveSteps_of_sharedBoard {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M_cy G : ℕ} [NeZero M_cy] {ζ : E} {hζ : IsPrimitiveRoot ζ M_cy} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {Z : Type} [Fintype Z]
    {top : Option (Whole m k) → ℝ} {R : ℝ}
    (S : Sheet A G) (Y₀ : Stage E S.fleet.work.env) (h₀ : Y₀.Flat)
    {Z₁ : Type} [Finite Z₁] [Nonempty Z₁] (A₁ : Env Z₁)
    (B : S.SharedBoard Y₀ h₀ A₁ N o top R Z)
    {τ : ℕ} {b : ℕ → ℕ}
    (T : Finset (FinPlace E))
    (a_step : ℕ) (ha_step : a_step ≤ τ + 1)
    (hdvd : ∀ i, b i ∣ b (i + a_step))
    {P_tr : Type} [Fintype P_tr] [Nonempty P_tr]
    (p_tr : ℕ → P_tr → ℝ) (d_tr : P_tr → ℝ) (base_tr D_res τ_fee ξ : ℝ)
    (hp_tr : ∀ s' m' i, p_tr s' i - p_tr m' i = Module.finrank ℚ E * (Real.log m' - Real.log s'))
    (hm_res : (∑ j, (B.B.c j).J.mass) = (extraSignals S.B S.fleet Y₀ h₀ A₁).scale)
    (hd_tr : (∑ j, (B.B.c j).J.mass * B.d j) =
      (extraSignals S.B S.fleet Y₀ h₀ A₁).scale * (𝔼 i, d_tr i))
    (hδ : ∀ i < τ + 1 + a_step,
      |residualCost W B.base (fun j => (B.reserve_active j).mono (B.B.c j).le) B.d
        ((G : ℝ) ^ 250) p_tr d_tr base_tr (extraSignals S.B S.fleet Y₀ h₀ A₁).scale (b i)| ≤ D_res)
    (hf : (extraSignals S.B S.fleet Y₀ h₀ A₁).κ * B.base.fee ≤
      τ_fee * (extraSignals S.B S.fleet Y₀ h₀ A₁).scale)
    (he : 2 * a_step * ((∑ v ∈ T, v.place.weight) * D_res) / ((τ + 1 : ℕ) : ℝ) + τ_fee ≤ ξ) :
    ReserveSteps W τ T (extraSignals S.B S.fleet Y₀ h₀ A₁).κ
      (extraSignals S.B S.fleet Y₀ h₀ A₁).scale ξ b :=
  mkReserveSteps T (extraSignals S.B S.fleet Y₀ h₀ A₁) B.base B.pure B.B.c B.z
    (fun j => (B.reserve_active j).mono (B.B.c j).le) B.d ((G : ℝ) ^ 250)
    a_step ha_step hdvd p_tr d_tr base_tr D_res τ_fee ξ
    hp_tr hm_res hd_tr hδ hf he

theorem reserveSteps_of_sharedBoard_gap_eq {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y N M_cy G : ℕ} [NeZero M_cy] {ζ : E} {hζ : IsPrimitiveRoot ζ M_cy} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    {W : WindowPrice.System E} {Z : Type} [Fintype Z]
    {top : Option (Whole m k) → ℝ} {R : ℝ}
    (S : Sheet A G) (Y₀ : Stage E S.fleet.work.env) (h₀ : Y₀.Flat)
    {Z₁ : Type} [Finite Z₁] [Nonempty Z₁] (A₁ : Env Z₁) (U₁ : Test E A₁) (hU₁ : U₁.Pure)
    (B : S.SharedBoard Y₀ h₀ A₁ N o top R Z)
    {τ : ℕ} {b : ℕ → ℕ} (seed : ∀ j : Fin (τ + 1), S.Seed W (b j))
    (T : Finset (FinPlace E))
    (a_step : ℕ) (ha_step : a_step ≤ τ + 1)
    (hdvd : ∀ i, b i ∣ b (i + a_step))
    {P_tr : Type} [Fintype P_tr] [Nonempty P_tr]
    (p_tr : ℕ → P_tr → ℝ) (d_tr : P_tr → ℝ) (base_tr D_res τ_fee ξ : ℝ)
    (hp_tr : ∀ s' m' i, p_tr s' i - p_tr m' i = Module.finrank ℚ E * (Real.log m' - Real.log s'))
    (hm_res : (∑ j, (B.B.c j).J.mass) = (extraSignals S.B S.fleet Y₀ h₀ A₁).scale)
    (hd_tr : (∑ j, (B.B.c j).J.mass * B.d j) =
      (extraSignals S.B S.fleet Y₀ h₀ A₁).scale * (𝔼 i, d_tr i))
    (hδ : ∀ i < τ + 1 + a_step,
      |residualCost W B.base (fun j => (B.reserve_active j).mono (B.B.c j).le) B.d
        ((G : ℝ) ^ 250) p_tr d_tr base_tr (extraSignals S.B S.fleet Y₀ h₀ A₁).scale (b i)| ≤ D_res)
    (hf : (extraSignals S.B S.fleet Y₀ h₀ A₁).κ * B.base.fee ≤
      τ_fee * (extraSignals S.B S.fleet Y₀ h₀ A₁).scale)
    (he : 2 * a_step * ((∑ v ∈ T, v.place.weight) * D_res) / ((τ + 1 : ℕ) : ℝ) + τ_fee ≤ ξ) :
    let res := reserveSteps_of_sharedBoard S Y₀ h₀ A₁ B T a_step ha_step hdvd
      p_tr d_tr base_tr D_res τ_fee ξ hp_tr hm_res hd_tr hδ hf he
    ∀ (j : Fin (τ + 1)) (v : FinPlace E),
      res.gap j v = (S.stage Y₀ h₀ A₁ B (seed j) U₁ hU₁).gap (b (j.val + res.a)) v := by
  intro res j v
  rfl

end ReserveAndR2Helpers

end

end Erdos137.FinalSheetHelpers

#print axioms Erdos137.FinalSheetHelpers.sphereTerm_eq_differentSum_arch
#print axioms Erdos137.FinalSheetHelpers.offset_eq_main_add_sphereTerm
#print axioms Erdos137.FinalSheetHelpers.current_square_eq_expect_ms
#print axioms Erdos137.FinalSheetHelpers.current_square_le_of_expect_ms
#print axioms Erdos137.FinalSheetHelpers.current_square_le_Y_sq
#print axioms Erdos137.FinalSheetHelpers.current_square_le_Y_sq_of_slack
#print axioms Erdos137.FinalSheetHelpers.current_square_le_Y_sq_of_offset
#print axioms Erdos137.FinalSheetHelpers.signals_widths_of_exp_offset
#print axioms Erdos137.FinalSheetHelpers.signals_rms_of_sphere
#print axioms Erdos137.FinalSheetHelpers.candidate_lt_earlier_row
#print axioms Erdos137.FinalSheetHelpers.earlierOrFillerIndex
#print axioms Erdos137.FinalSheetHelpers.card_laterGridSlots_le
#print axioms Erdos137.FinalSheetHelpers.sheet_placement_of_grid
#print axioms Erdos137.FinalSheetHelpers.sheet_placement_of_grid_len
#print axioms Erdos137.FinalSheetHelpers.sheet_oldLayout_of_grid
#print axioms Erdos137.FinalSheetHelpers.past_sum_len_le
#print axioms Erdos137.FinalSheetHelpers.past_card_le
#print axioms Erdos137.FinalSheetHelpers.sheet_placement_of_past
#print axioms Erdos137.FinalSheetHelpers.sheet_oldLayout_of_past
#print axioms Erdos137.FinalSheetHelpers.sheet_placement_of_empty_old
#print axioms Erdos137.FinalSheetHelpers.sheet_oldLayout_of_empty_old
#print axioms Erdos137.FinalSheetHelpers.rawSize_le_log_domain_card
#print axioms Erdos137.FinalSheetHelpers.rawSize_le_log_codomain_card
#print axioms Erdos137.FinalSheetHelpers.log_natCard_prod
#print axioms Erdos137.FinalSheetHelpers.log_natCard_pi
#print axioms Erdos137.FinalSheetHelpers.stageRun_budget_of_domain_cards
#print axioms Erdos137.FinalSheetHelpers.stageRun_budget_of_raw_bounds
#print axioms Erdos137.FinalSheetHelpers.stageRun_budget_of_rawSize_bounds
#print axioms Erdos137.FinalSheetHelpers.read_tap_pull_le
#print axioms Erdos137.FinalSheetHelpers.read_tap_pi_le_testPi_tray
#print axioms Erdos137.FinalSheetHelpers.stageRun_input_of_varFirst
#print axioms Erdos137.FinalSheetHelpers.stageRun_input_of_varFirst_tray
#print axioms Erdos137.FinalSheetHelpers.stageRun_input_of_ctx_first
#print axioms Erdos137.FinalSheetHelpers.stageRun_input_of_pi_tray
#print axioms Erdos137.FinalSheetHelpers.reserveRawTap
#print axioms Erdos137.FinalSheetHelpers.reserveNoBasal
#print axioms Erdos137.FinalSheetHelpers.reserveRawTap_pure
#print axioms Erdos137.FinalSheetHelpers.reserveNoBasal_pure
#print axioms Erdos137.FinalSheetHelpers.reserveRawTap_read_eq_stamp_sum
#print axioms Erdos137.FinalSheetHelpers.reserveNoBasal_add_basal_read_eq
#print axioms Erdos137.FinalSheetHelpers.prefixGap_congr_read
#print axioms Erdos137.FinalSheetHelpers.mkReserveSteps_of_stageRun_gap_eq
#print axioms Erdos137.FinalSheetHelpers.reserveSteps_of_sharedBoard
#print axioms Erdos137.FinalSheetHelpers.reserveSteps_of_sharedBoard_gap_eq
