import UpFinalStageTransfer
import UpChebPriceCommon
import UpChebPriceBills

namespace Erdos137.FinalStage

open NumberField Finset Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus WindowPrice Profile
open Erdos137.Relative Erdos137.Up Erdos137.Up.Calendar
open Erdos137.Price Erdos137.Price.D5
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Calibration
open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

section CarryHelpers

variable {K : Type} [Field K] [NumberField K]

theorem prefixPower_ne (T₀ : Finset (FinPlace K)) (b₀ r i : ℕ) :
    NeZero (Carry.prefixPower T₀ b₀ r i) :=
  Carry.prefix_ne T₀ b₀ r i

theorem prefixPower_shift_dvd {T₀ T : Finset (FinPlace K)}
    (hsupp : Carry.support T = Carry.support T₀)
    {a r l : ℕ} (ha : l ≤ a * r) (b₀ i : ℕ) :
    Carry.prefixPower T₀ b₀ r i * (Carry.support T) ^ l ∣
      Carry.prefixPower T₀ b₀ r (i + a) := by
  rw [hsupp]
  exact Carry.shift_dvd T₀ ha b₀ i

theorem prefixPower_log_le (T₀ : Finset (FinPlace K)) {b₀ r τ : ℕ} {bound : ℝ}
    (hlog : ((b₀ : ℝ) + (τ : ℝ) * (r : ℝ)) * Real.log (Carry.support T₀) ≤ bound)
    (j : Fin (τ + 1)) :
    Real.log (Carry.prefixPower T₀ b₀ r j.val) ≤ bound := by
  rw [Carry.prefix_log]
  have h1 : (j.val : ℝ) ≤ (τ : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hsup : 0 ≤ Real.log (Carry.support T₀) := by
    apply Real.log_nonneg
    exact_mod_cast Carry.support_pos T₀
  have h2 : (b₀ : ℝ) + (j.val : ℝ) * (r : ℝ) ≤ (b₀ : ℝ) + (τ : ℝ) * (r : ℝ) := by
    gcongr
  exact (mul_le_mul_of_nonneg_right h2 hsup).trans hlog

theorem prefixPower_units {T₀ T : Finset (FinPlace K)}
    (hT : Carry.Closed T) (hsupp : Carry.support T = Carry.support T₀)
    (b₀ r i : ℕ) (v : FinPlace K) (hv : v ∉ T) :
    v.abv (Carry.prefixPower T₀ b₀ r i) = 1 := by
  have heq : Carry.prefixPower T₀ b₀ r i = Carry.prefixPower T b₀ r i := by
    simp only [Carry.prefixPower, hsupp]
  rw [heq]
  exact Carry.Closed.prefix_units hT b₀ r i v hv

theorem prefixPower_log_eventually (T₀ : Finset (FinPlace K)) (l b₀ : ℕ)
    {τ_fn : ℕ → ℕ} (C₀ : ℝ)
    (hτ : ∀ᶠ G : ℕ in atTop, (τ_fn G : ℝ) ≤ C₀ * (G : ℝ) ^ 38) :
    ∀ᶠ G : ℕ in atTop,
      ((b₀ : ℝ) + (τ_fn G : ℝ) * (l : ℝ)) * Real.log (Carry.support T₀) ≤
        (1 : ℝ) * (G : ℝ) ^ 40 := by
  have hsup_nn : 0 ≤ Real.log (Carry.support T₀) := by
    apply Real.log_nonneg
    exact_mod_cast Carry.support_pos T₀
  let B : ℝ := ((b₀ : ℝ) + max C₀ 0 * (l : ℝ)) * Real.log (Carry.support T₀) + 1
  have hB : 0 ≤ B := by positivity
  filter_upwards [hτ, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max B 1))]
    with G hτG hG
  have hG1 : 1 ≤ (G : ℝ) := (le_max_right B 1).trans hG
  have hGB : B ≤ (G : ℝ) := (le_max_left B 1).trans hG
  have hτ' : (τ_fn G : ℝ) ≤ max C₀ 0 * (G : ℝ) ^ 38 :=
    hτG.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
  have hG38 : (1 : ℝ) ≤ (G : ℝ) ^ 38 := one_le_pow₀ hG1
  have hlin : (b₀ : ℝ) + (τ_fn G : ℝ) * (l : ℝ) ≤
      ((b₀ : ℝ) + max C₀ 0 * (l : ℝ)) * (G : ℝ) ^ 38 := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg b₀) hG38)
      (by
        calc
          (τ_fn G : ℝ) * (l : ℝ) ≤ max C₀ 0 * (G : ℝ) ^ 38 * (l : ℝ) :=
            mul_le_mul_of_nonneg_right hτ' (Nat.cast_nonneg l)
          _ = max C₀ 0 * (l : ℝ) * (G : ℝ) ^ 38 := by ring)
  calc
    ((b₀ : ℝ) + (τ_fn G : ℝ) * (l : ℝ)) * Real.log (Carry.support T₀)
      ≤ ((b₀ : ℝ) + max C₀ 0 * (l : ℝ)) * (G : ℝ) ^ 38 * Real.log (Carry.support T₀) :=
        mul_le_mul_of_nonneg_right hlin hsup_nn
    _ ≤ B * (G : ℝ) ^ 38 := by
        rw [mul_right_comm _ ((G : ℝ) ^ 38)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : ((b₀ : ℝ) + max C₀ 0 * (l : ℝ)) * Real.log (Carry.support T₀) ≤ B := by
          dsimp only [B]; linarith
        exact this
    _ ≤ (G : ℝ) * (G : ℝ) ^ 38 :=
        mul_le_mul_of_nonneg_right hGB (by positivity)
    _ ≤ (G : ℝ) ^ 39 * (G : ℝ) := by
        have : (G : ℝ) * (G : ℝ) ^ 38 = (G : ℝ) ^ 39 := by ring
        rw [this]
        exact le_mul_of_one_le_right (by positivity) hG1
    _ = (1 : ℝ) * (G : ℝ) ^ 40 := by ring

end CarryHelpers

section FeeHelpers

variable {E X Y : Type} [Field E] [NumberField E]
  [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}

omit [Nonempty X] in
theorem rms_pull_fst (w : Win E A) :
    (w.pull (Env.local_fst (B := B))).rms = w.rms := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hu : @Finset.univ (X × Y) (Fintype.ofFinite _) =
      (Finset.univ : Finset X) ×ˢ (Finset.univ : Finset Y) := by
    ext ⟨x, y⟩
    simp
  simp only [Win.rms, Win.pull, hu, Finset.expect_product, Function.comp_apply]
  refine congrArg (fun z => Real.log ((if w.cut.J = w.cut.I then (1 : ℝ) else 3) +
      Real.exp (2 * w.tau) * z) / 2) ?_
  refine Finset.expect_congr rfl fun σ _ => ?_
  refine Finset.expect_congr rfl fun x _ => ?_
  convert Finset.expect_const (Finset.univ_nonempty (α := Y)) (‖σ ((w.x x : E) / w.d)‖ ^ 2)

omit [Nonempty Y] in
theorem rms_pull_snd (w : Win E B) :
    (w.pull (Env.local_snd (A := A))).rms = w.rms := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hu : @Finset.univ (X × Y) (Fintype.ofFinite _) =
      (Finset.univ : Finset X) ×ˢ (Finset.univ : Finset Y) := by
    ext ⟨x, y⟩
    simp
  simp only [Win.rms, Win.pull, hu, Finset.expect_product, Function.comp_apply]
  refine congrArg (fun z => Real.log ((if w.cut.J = w.cut.I then (1 : ℝ) else 3) +
      Real.exp (2 * w.tau) * z) / 2) ?_
  refine Finset.expect_congr rfl fun σ _ => ?_
  convert Finset.expect_const (Finset.univ_nonempty (α := X))
    (𝔼 j : Y, ‖σ ((w.x j : E) / w.d)‖ ^ 2)

omit [Nonempty X] in
theorem fee_pull_fst (t : Test E A) :
    (t.pull (Env.local_fst (B := B))).fee = t.fee := by
  induction t using Test.induct2 with
  | zero => simp
  | tap x h => simp
  | win w D h =>
      simp only [Test.win, Test.pull_run, Test.fee_run, Cmd.pull, Cmd.fee]
      rw [rms_pull_fst w]
      rfl
  | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]

omit [Nonempty Y] in
theorem fee_pull_snd (t : Test E B) :
    (t.pull (Env.local_snd (A := A))).fee = t.fee := by
  induction t using Test.induct2 with
  | zero => simp
  | tap x h => simp
  | win w D h =>
      simp only [Test.win, Test.pull_run, Test.fee_run, Cmd.pull, Cmd.fee]
      rw [rms_pull_snd w]
      rfl
  | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]

theorem rms_pull_flat (P : Stage E A) (hP : P.Flat) (w : Win E A) :
    (w.pull P.loc).rms = w.rms := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite P.Y
  simp only [Win.rms, Win.pull, Function.comp_apply]
  refine congrArg (fun z => Real.log ((if w.cut.J = w.cut.I then (1 : ℝ) else 3) +
      Real.exp (2 * w.tau) * z) / 2) ?_
  refine Finset.expect_congr rfl fun σ _ => ?_
  convert Stage.Flat.mean hP (fun x => ‖σ ((w.x x : E) / w.d)‖ ^ 2)

theorem fee_pull_flat (P : Stage E A) (hP : P.Flat) (t : Test E A) :
    (t.pull P.loc).fee = t.fee := by
  induction t using Test.induct2 with
  | zero => simp
  | tap x h => simp
  | win w D h =>
      simp only [Test.win, Test.pull_run, Test.fee_run, Cmd.pull, Cmd.fee]
      rw [rms_pull_flat P hP w]
      rfl
  | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]

end FeeHelpers

section StageFeeHelpers

variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
  {A : Arrangement hζ V U fee D}
  {o : Option (Whole m k) → ℕ} {P : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}

omit [IsGalois ℚ E] [IsTotallyComplex E] in
omit [IsGalois ℚ E] [IsTotallyComplex E] in
theorem rawPrefix_taps {I : Type} [Fintype I]
    (B : Signals I E X Y G) {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Y → Sector} {J : Sector}
    (F : Group B e H f J) (Y₀ : Stage E F.work.env) (N₀ : ℕ) (T₀ : ℝ) :
    (Shadow.rawPrefix B F Y₀ N₀ T₀).Taps := by
  simp [Shadow.rawPrefix, Erdos137.Price.typedPrefix, Test.Taps]

omit [IsGalois ℚ E] [IsTotallyComplex E] in
theorem auxiliary_fee_zero {I : Type} [Fintype I]
    (B : Signals I E X Y G) {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Y → Sector} {J : Sector}
    (F : Group B e H f J) (Y₀ : Stage E F.work.env) (hY₀ : Y₀.Flat) :
    (auxiliary B F Y₀ hY₀).fee = 0 :=
  (aux_taps B F Y₀ hY₀).fee

omit [IsGalois ℚ E] [IsTotallyComplex E] in
theorem priorTail_zero_fee {I : Type} [Fintype I]
    (B : Signals I E X Y G) {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Y → Sector} {J : Sector}
    (F : Group B e H f J) (Y₀ : Stage E F.work.env) (hY₀ : Y₀.Flat)
    {ι : Type} [Fintype ι] (a : ι → Track E B.env) (o : Finset ι) :
    (show Test E (loaded B F Y₀ hY₀).env from
      priorTail B F Y₀ hY₀ (0 : Test E (loaded B F Y₀ hY₀).env) a o).fee =
      (archived a o).fee := by
  let t₀ : Test E (loaded B F Y₀ hY₀).env :=
    ((archived a o).pull F.work.loc).pull Y₀.loc
  have hz : (show Test E (loaded B F Y₀ hY₀).env from
      priorTail B F Y₀ hY₀ (0 : Test E (loaded B F Y₀ hY₀).env) a o).fee =
      t₀.fee + (0 : Test E (loaded B F Y₀ hY₀).env).fee := by
    change (t₀ + (0 : Test E (loaded B F Y₀ hY₀).env)).fee = _
    exact Test.fee.map_add _ _
  have h0 : (0 : Test E (loaded B F Y₀ hY₀).env).fee = 0 := Test.fee.map_zero
  rw [hz, h0, add_zero]
  have ht0 : t₀.fee = (((archived a o).pull F.work.loc).pull Y₀.loc).fee := rfl
  rw [ht0, fee_pull_flat Y₀ hY₀, fee_pull_flat F.work F.flat]

omit [IsGalois ℚ E] [IsTotallyComplex E] in
theorem fullAux_zero_fee {I : Type} [Fintype I]
    (B : Signals I E X Y G) {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Y → Sector} {J : Sector}
    (F : Group B e H f J) (Y₀ : Stage E F.work.env) (hY₀ : Y₀.Flat)
    {ι : Type} [Fintype ι] (a : ι → Track E B.env) (o : Finset ι)
    (N₀ : ℕ) (T₀ : ℝ) {Y₁ : Type} [Finite Y₁] [Nonempty Y₁] {A₁ : Env Y₁}
    (U₁ : Test E A₁) (Q₁ : Test E ((extraSignals B F Y₀ hY₀ A₁).env)) :
    (fullAux B F Y₀ hY₀ (0 : Test E (loaded B F Y₀ hY₀).env) a o N₀ T₀ U₁ Q₁).fee =
      (archived a o).fee + U₁.fee + Q₁.fee := by
  let p₁ : Test E (extraSignals B F Y₀ hY₀ A₁).env :=
    (primaryAux B F Y₀ hY₀ (0 : Test E (loaded B F Y₀ hY₀).env) a o N₀ T₀).pull
      (Env.local_fst (A := (loaded B F Y₀ hY₀).env) (B := A₁))
  let u₁ : Test E (extraSignals B F Y₀ hY₀ A₁).env :=
    U₁.pull (Env.local_snd (A := (loaded B F Y₀ hY₀).env) (B := A₁))
  have h1 : (fullAux B F Y₀ hY₀ (0 : Test E (loaded B F Y₀ hY₀).env) a o N₀ T₀ U₁ Q₁).fee =
      p₁.fee + (u₁.fee + Q₁.fee) := by
    change (p₁ + (u₁ + Q₁)).fee = _
    rw [Test.fee.map_add, Test.fee.map_add]
  have hp1 : p₁.fee =
      (primaryAux B F Y₀ hY₀ (0 : Test E (loaded B F Y₀ hY₀).env) a o N₀ T₀).fee :=
    fee_pull_fst _
  have hu1 : u₁.fee = U₁.fee := fee_pull_snd _
  let pr : Test E (loaded B F Y₀ hY₀).env :=
    priorAux B F Y₀ hY₀ (0 : Test E (loaded B F Y₀ hY₀).env) a o
  let rp : Test E (loaded B F Y₀ hY₀).env := Shadow.rawPrefix B F Y₀ N₀ T₀
  have h2 : (primaryAux B F Y₀ hY₀ (0 : Test E (loaded B F Y₀ hY₀).env) a o N₀ T₀).fee =
      pr.fee + rp.fee := by
    change (pr + rp).fee = _
    exact Test.fee.map_add pr rp
  let ax : Test E (loaded B F Y₀ hY₀).env := auxiliary B F Y₀ hY₀
  let pt : Test E (loaded B F Y₀ hY₀).env :=
    priorTail B F Y₀ hY₀ (0 : Test E (loaded B F Y₀ hY₀).env) a o
  have h3 : pr.fee = ax.fee + pt.fee := by
    change (ax + pt).fee = _
    exact Test.fee.map_add ax pt
  have hax : ax.fee = 0 := auxiliary_fee_zero B F Y₀ hY₀
  have hpt : pt.fee = (archived a o).fee := priorTail_zero_fee B F Y₀ hY₀ a o
  have hrp : rp.fee = (Shadow.rawPrefix B F Y₀ N₀ T₀).fee := rfl
  have hrp0 : (Shadow.rawPrefix B F Y₀ N₀ T₀).fee = 0 := (rawPrefix_taps B F Y₀ N₀ T₀).fee
  rw [h1, hp1, hu1, h2, h3, hax, hpt, hrp, hrp0]
  ring

omit [IsTotallyComplex E] in
theorem assembly_aux_fee_eq {N₀ : ℕ} (p : Assembly P A G N₀) (Q₁ : Test E p.signals.env) :
    (p.aux Q₁).fee = (archived p.tracks p.old).fee + p.U₁.fee + Q₁.fee := by
  dsimp only [Assembly.aux, Assembly.signals]
  exact fullAux_zero_fee p.B p.F p.Y p.flatY p.tracks p.old N₀ p.T p.U₁ Q₁

omit [IsTotallyComplex E] in
theorem stageRun_aux_fee_eq (u : StageRun P A o Z G N s top R) :
    u.c.aux.fee = (archived u.p.tracks u.p.old).fee + u.p.U₁.fee := by
  dsimp only [StageRun.c]
  rw [assembly_aux_fee_eq u.p (basal (boardValues_typed u.B u.ht) u.d),
    (basal_taps _ _).fee, add_zero]

omit [IsGalois ℚ E] [IsTotallyComplex E] in
theorem kappa_mul_fee_le_of {κ scale err fee_val F_max θ : ℝ}
    (hκ : κ = Real.exp (-θ)) (hfee : fee_val ≤ F_max)
    (hbound : Real.exp (-θ) * max F_max 0 ≤ err / 4 * scale) :
    κ * fee_val ≤ err / 4 * scale := by
  rw [hκ]
  have hexp : 0 ≤ Real.exp (-θ) := (Real.exp_pos (-θ)).le
  exact (mul_le_mul_of_nonneg_left (hfee.trans (le_max_left F_max 0)) hexp).trans hbound

theorem eventually_exp_neg_mul_le {scale err F_max : ℝ}
    (hs : 0 < scale) (herr : 0 < err) :
    ∀ᶠ θ : ℝ in atTop, Real.exp (-θ) * max F_max 0 ≤ err / 4 * scale := by
  have ht : Tendsto (fun θ : ℝ => Real.exp (-θ) * max F_max 0) atTop (𝓝 0) := by
    have h0 : Tendsto (fun θ : ℝ => Real.exp (-θ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using h0.mul_const (max F_max 0)
  exact (ht.eventually (gt_mem_nhds (mul_pos (div_pos herr (by norm_num)) hs))).mono
    fun _ h => h.le

end StageFeeHelpers

section RunHelpers

variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
  {A : Arrangement hζ V U fee D}
  {o : Option (Whole m k) → ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}

local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2*N) (Whole m k)

set_option maxHeartbeats 1400000 in
omit [IsTotallyComplex E] in
def mod_input_le (u : StageRun W A o Z G N s top R) [NeZero s]
    {ρ : Type} [Fintype ρ] {a₁ : u.p.Y₁ → ρ → 𝓞 E} {J : Sector}
    (ha₁ : u.p.A₁.Typed J a₁)
    (ht : ∀ (v : FinPlace E) (L₀ : ScaledModel v u.p.signals.κ),
      (tray ha₁ s u.p.T).read L₀ ≤ u.p.U₁.read L₀)
    (hside : ∀ x y : u.p.signals.S, (∀ k, modO s (a₁ x.2 k) = modO s (a₁ y.2 k)) →
      ∀ (j : Z) (l : Γ), (∀ i, l ≠ .inl (.inl i)) →
      modO s (boardValues u.B j x l) = modO s (boardValues u.B j y l)) :
    u.Input where
  Q := ρ → ModO E s
  code := fun x k => modO s (a₁ x k)
  const := by
    intro x y hx hy j l
    by_cases h : ∃ i, l = .inl (.inl i)
    · obtain ⟨i, rfl⟩ := h
      exact u.main_mod x y hx j i
    exact hside x y (congrFun hy) j l (not_exists.mp h)
  tap := fun v L₀ => (prefix_le ha₁).trans (ht v L₀)

set_option maxHeartbeats 1200000 in
omit [IsTotallyComplex E] in
def literal_input_le (u : StageRun W A o Z G N s top R) [NeZero s]
    {ρ : Type} [Fintype ρ] {a₁ : u.p.Y₁ → ρ → 𝓞 E} {J : Sector}
    (ha₁ : u.p.A₁.Typed J a₁)
    (ht : ∀ (v : FinPlace E) (L₀ : ScaledModel v u.p.signals.κ),
      (tray ha₁ s u.p.T).read L₀ ≤ u.p.U₁.read L₀)
    (side : Z → Γ → ρ)
    (hs : ∀ (x : u.p.signals.S) (j : Z) (l : Γ), (∀ i, l ≠ .inl (.inl i)) →
      boardValues u.B j x l = a₁ x.2 (side j l)) : u.Input :=
  mod_input_le u ha₁ ht fun x y h j l hl => by rw [hs x j l hl, hs y j l hl, h]

omit [IsTotallyComplex E] in
def literal_input_add_right (u : StageRun W A o Z G N s top R) [NeZero s]
    {ρ : Type} [Fintype ρ] {a₁ : u.p.Y₁ → ρ → 𝓞 E} {J : Sector}
    (ha₁ : u.p.A₁.Typed J a₁) {R₁ : Test E u.p.A₁}
    (ht : u.p.U₁ = R₁ + tray ha₁ s u.p.T)
    (side : Z → Γ → ρ)
    (hs : ∀ (x : u.p.signals.S) (j : Z) (l : Γ), (∀ i, l ≠ .inl (.inl i)) →
      boardValues u.B j x l = a₁ x.2 (side j l)) : u.Input :=
  literal_input_le u ha₁ (fun _ L₀ => by rw [ht]; exact read_le_add_right L₀ _ _) side hs

omit [IsTotallyComplex E] in
def literal_input_add_left (u : StageRun W A o Z G N s top R) [NeZero s]
    {ρ : Type} [Fintype ρ] {a₁ : u.p.Y₁ → ρ → 𝓞 E} {J : Sector}
    (ha₁ : u.p.A₁.Typed J a₁) {R₁ : Test E u.p.A₁}
    (ht : u.p.U₁ = tray ha₁ s u.p.T + R₁)
    (side : Z → Γ → ρ)
    (hs : ∀ (x : u.p.signals.S) (j : Z) (l : Γ), (∀ i, l ≠ .inl (.inl i)) →
      boardValues u.B j x l = a₁ x.2 (side j l)) : u.Input :=
  literal_input_le u ha₁ (fun _ L₀ => by rw [ht]; exact read_le_add_left L₀ _ _) side hs

set_option maxHeartbeats 1200000 in
omit [IsGalois ℚ E] [IsTotallyComplex E] in
def budget_of_raw_bounds (u : StageRun W A o Z G N s top R) {C : ℝ}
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
    (F₁ : Z → (L₁ → 𝓞 E) → Γ → 𝓞 E) (F₂ : Z → (L₂ → 𝓞 E) → Γ → 𝓞 E)
    (rows : ∀ j, boardValues u.B j = F₁ j ∘ f₁) (letters : ∀ j, u.z j = F₂ j ∘ f₂)
    (b₁ : Module.Basis J₁ ℤ (𝓞 E)) (b₂ : Module.Basis J₂ ℤ (𝓞 E))
    {w₁ w₂ D₁ D₂ C₁ C₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hD₁ : w₁ ≤ D₁ * (G : ℝ) ^ 100) (hD₂ : w₂ ≤ D₂ * (G : ℝ) ^ 100)
    (hC₁ : (Fintype.card L₁ : ℝ) ≤ Fintype.card u.p.B.J * (batch G : ℝ) * C₁)
    (hC₂ : (Fintype.card L₂ : ℝ) ≤ Fintype.card u.p.B.J * (batch G : ℝ) * C₂)
    (hwt₁ : ∀ x l, Within b₁ w₁ (f₁ x l))
    (hwt₂ : ∀ x l, Within b₂ w₂ (f₂ x l))
    (hraw : u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err +
      u.p.B.scale * (2 * (2 * C₁ * Fintype.card J₁ * (Real.log 3 + D₁)) * (G : ℝ) ^ 106 +
        (2 * C₂ * Fintype.card J₂ * (Real.log 3 + D₂)) * (G : ℝ) ^ 106) ≤
      u.p.B.scale * (C * (G : ℝ) ^ 110)) :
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
  M₁ := L₁ → 𝓞 E
  M₂ := L₂ → 𝓞 E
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
    have r1 := raw_normalized b₁ f₁ u.p.B hG hw₁ hD₁ hC₁ hH hH6 hp₁ hwt₁
    have r2 := raw_normalized b₂ f₂ u.p.B hG hw₂ hD₂ hC₂ hH hH6 hp₂ hwt₂
    linarith only [hraw, r1, r2]

omit [IsTotallyComplex E] in
def mkReserveSteps
    {τ : ℕ} {b : ℕ → ℕ}
    (T : Finset (FinPlace E))
    (S : Signals (Whole m k) E X Y G)
    {Y₂ : Type} [Finite Y₂] [Nonempty Y₂] {A₂ : Env Y₂}
    (res_base : Test E A₂) (h_base_pure : res_base.Pure)
    (c_res : Z → Cut) (z_res : Z → Y₂ → Γ → 𝓞 E)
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
    (he : 2 * a_step * ((∑ v ∈ T, v.place.weight) * D_res) / ((τ + 1 : ℕ) : ℝ) + τ_fee ≤ ξ) :
    ReserveSteps W τ T S.κ S.scale ξ b where
  a := a_step
  ha := ha_step
  δ := fun i => residualCost W res_base hz_res d_res H_res p_tr d_tr base_tr S.scale (b i)
  D := D_res
  τ := τ_fee
  H := H_res
  hδ := hδ
  Z := Y₂
  J := Z
  β := Γ
  B := fun _ => A₂
  T := fun i => res_base + footing hz_res d_res H_res (b i)
  ht := fun i => (Test.all_add ..).mpr ⟨h_base_pure, (footing_taps _ _ _ _).pure⟩
  c := fun _ => c_res
  z := fun _ => z_res
  hz := fun _ => hz_res
  d := fun _ => d_res
  hb := fun i =>
    (prefix_increment W res_base hz_res d_res H_res (b i) (b (i.val + a_step))
      p_tr d_tr base_tr S.scale_pos (hdvd i.val) (hp_tr _ _) hm_res hd_tr).le
  hf := fun i => by
    rw [map_add, (footing_taps _ _ _ _).fee, add_zero]
    exact hf
  he := he

theorem mkReserveSteps_gap_eq
    {τ : ℕ} {b : ℕ → ℕ}
    (T : Finset (FinPlace E))
    (S : Signals (Whole m k) E X Y G)
    (u : ∀ j : Fin (τ + 1), StageRun W A o Z G N (b j) top R)
    {Y₂ : Type} [Finite Y₂] [Nonempty Y₂] {A₂ : Env Y₂}
    (res_base : Test E A₂) (h_base_pure : res_base.Pure)
    (c_res : Z → Cut) (z_res : Z → Y₂ → Γ → 𝓞 E)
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
    ∀ (j : Fin (τ + 1)) (v : FinPlace E),
      (mkReserveSteps T S res_base h_base_pure c_res z_res hz_res d_res H_res
        a_step ha_step hdvd p_tr d_tr base_tr D_res τ_fee ξ
        hp_tr hm_res hd_tr hδ hf he).gap j v =
      (u j).gap (b (j.val + a_step)) v :=
  hgap

end RunHelpers

end

end Erdos137.FinalStage

#print axioms Erdos137.FinalStage.prefixPower_shift_dvd
#print axioms Erdos137.FinalStage.prefixPower_log_le
#print axioms Erdos137.FinalStage.prefixPower_units
#print axioms Erdos137.FinalStage.prefixPower_log_eventually
#print axioms Erdos137.FinalStage.fee_pull_fst
#print axioms Erdos137.FinalStage.fee_pull_snd
#print axioms Erdos137.FinalStage.fee_pull_flat
#print axioms Erdos137.FinalStage.priorTail_zero_fee
#print axioms Erdos137.FinalStage.fullAux_zero_fee
#print axioms Erdos137.FinalStage.stageRun_aux_fee_eq
#print axioms Erdos137.FinalStage.kappa_mul_fee_le_of
#print axioms Erdos137.FinalStage.eventually_exp_neg_mul_le
#print axioms Erdos137.FinalStage.mod_input_le
#print axioms Erdos137.FinalStage.literal_input_le
#print axioms Erdos137.FinalStage.literal_input_add_right
#print axioms Erdos137.FinalStage.literal_input_add_left
#print axioms Erdos137.FinalStage.budget_of_raw_bounds
#print axioms Erdos137.FinalStage.mkReserveSteps
#print axioms Erdos137.FinalStage.mkReserveSteps_gap_eq
