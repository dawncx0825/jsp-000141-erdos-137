import UpFinalOpenGood
import UpTensorJoinSelect
import UpChebPriceFinish
import ScalarFrameEndPrefix
import OAI.NumberTheory.Beal.Jets.PrismConstruction

namespace Erdos137.FinalOpen

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open NumberField Finset Real
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Calibration
open Erdos137.Calibration.Edge
open Erdos137.Calibration.Edge.Joint
open Erdos137.Price
open scoped Classical BigOperators

noncomputable section
set_option autoImplicit false

attribute [local instance] Erdos137.Up.Signals.fin Erdos137.Up.Signals.ne
  Erdos137.Up.Signals.enum Erdos137.Up.Signals.inh

/-! ### Part 1: Algebraic Alignment Between `Packets`, `Modrow`, `Tray`, and `Output.blank` -/

lemma cut_eq_full_of_le {J : Cone.Sector} (c : Cut) (hJ : J ≤ c.J) (hI : c.I ≤ J) :
    c = Cut.full J := by
  cases c with
  | mk cI cJ hle =>
    dsimp at hJ hI hle
    have hIeq : cI = J := le_antisymm hI (hJ.trans hle)
    have hJeq : cJ = J := le_antisymm (hle.trans hI) hJ
    subst hIeq hJeq
    rfl

theorem prefixRate_eq_finrank_mul_log (K : Type) [Field K] [NumberField K] (m : ℕ) :
    Packets.prefixRate K m = (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by
  simp [Packets.prefixRate, Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card,
    nsmul_eq_mul]

theorem menu_slope_eq_one_sub_prefixRate {K α β σ : Type} [Field K] [NumberField K] {G n : ℕ}
    (C : Menu K α β σ G n) (m : ℕ) :
    C.slope m = C.slope 1 - Packets.prefixRate K m := by
  simp only [Menu.slope, Packets.prefixRate, Finset.sum_sub_distrib, Nat.cast_one, Real.log_one,
    sub_zero]
  ring

theorem log_card_fun_modO {K Q : Type} [Field K] [NumberField K] [Fintype Q]
    {b m : ℕ} [NeZero m] :
    Real.log (Nat.card (Q × Fin b → ModO K m)) =
      (Fintype.card Q : ℝ) * (b : ℝ) * (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by
  rw [Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Q),
    ModO.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem scale_mul_prefixRate_eq {K : Type} [Field K] [NumberField K]
    (G n b : ℕ) (ω : ℝ) (m : ℕ) :
    Joint.scale G n b ω * Packets.prefixRate K m =
      ω * ((Fintype.card (Fin G → Fin n) : ℝ) * (b : ℝ) *
        (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ)) := by
  rw [prefixRate_eq_finrank_mul_log, Joint.scale]
  ring

theorem outputs_modrow_full_eq_tray {K : Type} [Field K] [NumberField K] {G n b : ℕ}
    {J : Cone.Sector} (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J) (hc_eq : ∀ u, c u = Cut.full J)
    (U : Page K (Fin G → Fin n) b J) (k : ℕ) (t : ℝ) :
    Prior.outputs (modrow c hc k t) U.typed =
      Prior.tray (U.typed.post Prior.flat) k t := by
  unfold Prior.outputs Prior.tray
  refine Fintype.sum_equiv (Equiv.prodComm (Fin b) (Fin G → Fin n)) _ _ fun i => ?_
  exact congrArg (fun z => WindowPrice.Test.run (.tap z) t)
    (Tap.ext (hc_eq i.1) rfl rfl)

theorem plain_packet_full_eq_tray {K Λ : Type} [Field K] [NumberField K] {G n b : ℕ}
    {J : Cone.Sector} (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (hc_eq : ∀ u, c u = Cut.full J) (U : Page K (Fin G → Fin n) b J)
    (k : Λ → ℕ) (top ω : ℝ) (credit : Λ → ℝ) (l : Λ) (d : ℝ) :
    let A := packet c hc U k top ω credit
    Calibration.plain A.c A.Φ A.typed (A.T l) d =
      U.marker + Prior.tray (U.typed.post Prior.flat) 0 d +
        Prior.tray (U.typed.post Prior.flat) (k l) top := by
  intro A
  unfold Calibration.plain Calibration.batch
  change (U.marker + Prior.outputs (modrow c hc (k l) top) U.typed) +
      ∑ u : Fin b, ∑ j : Fin G → Fin n,
        WindowPrice.Test.tap
          { cut := c u
            x := datum (m := fun _ : Fin G => n) (form U u) j
            typed := ((Joint.typed c hc U u j).mono (c u).le)
            m := 0 } d =
    U.marker + Prior.tray (U.typed.post Prior.flat) 0 d +
      Prior.tray (U.typed.post Prior.flat) (k l) top
  have h0 :
      ∑ u : Fin b, ∑ j : Fin G → Fin n,
          WindowPrice.Test.tap
            { cut := c u
              x := datum (m := fun _ : Fin G => n) (form U u) j
              typed := ((Joint.typed c hc U u j).mono (c u).le)
              m := 0 } d =
        Prior.tray (U.typed.post Prior.flat) 0 d := by
    let g : Fin b × (Fin G → Fin n) → WindowPrice.Test K U.env := fun p =>
      WindowPrice.Test.tap
        { cut := c p.1
          x := datum (m := fun _ : Fin G => n) (form U p.1) p.2
          typed := ((Joint.typed c hc U p.1 p.2).mono (c p.1).le)
          m := 0 } d
    change ∑ u : Fin b, ∑ j : Fin G → Fin n, g (u, j) = Prior.tray (U.typed.post Prior.flat) 0 d
    rw [← Fintype.sum_prod_type g]
    unfold Prior.tray
    refine Fintype.sum_equiv (Equiv.prodComm (Fin b) (Fin G → Fin n)) _ _ fun i => ?_
    exact congrArg (fun z => WindowPrice.Test.run (.tap z) d)
      (Tap.ext (hc_eq i.1) (funext fun ω' => Joint.single U i.1 i.2 ω') rfl)
  rw [h0, outputs_modrow_full_eq_tray c hc hc_eq U (k l) top]
  exact add_right_comm _ _ _

theorem current_blank {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Cone.Sector} {t e : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Cone.Sector} {T : Finset P} {J : Cone.Sector}
    {weight : P → ℝ} [Fintype ι] [Fintype Z] [Fintype Q]
    {X : Type} [Finite X] [Nonempty X] {A : Cone.Env X}
    (f : ι → X → 𝓞 K) (hf : ∀ j, A.Typed (S j) (f j))
    (F : Factory K Z Q n e H weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    Output.current (Output.blank f hf t) F hs =
      Prior.page (F.run (Alphabet.typedBefore S f hf p hs)) 0 0 := by
  unfold Output.current Alphabet.now Output.blank Alphabet.capacity
  simp only [Finset.univ_eq_empty, Finset.sum_empty]

theorem snapshot_blank {K σ : Type} [Field K] [NumberField K] {G n b : ℕ} {top : ℝ}
    (L : Plan K σ G n b top) {X : Type} [Finite X] [Nonempty X] {A : Cone.Env X}
    (f : L.ι → X → 𝓞 K) (hf : ∀ j, A.Typed (L.S j) (f j))
    (hinit : L.init = Output.blank f hf L.t) :
    L.snapshot (fun _ => none) =
      Prior.page (L.F.run (Alphabet.typedBefore L.S f hf L.p L.hs)) 0 0 := by
  rw [Plan.snapshot, L.init_eq, hinit]
  exact current_blank f hf L.F L.hs

/-! ### Part 2: `LowerStart`-Compatible Packet & Deterministic `Env.pi` Midpoint Bounds -/

theorem packetsError_midpoint_of_cost {K Λ : Type} [Field K] [NumberField K]
    [Profiles] {G n b : ℕ} (W : WindowPrice.System K) (A : Packets K Λ G n b)
    {α β σ : Type} (C : Menu K α β σ G n) (k : Λ → ℕ) (top ζ : ℝ)
    (hdiv : 0 < A.divisor) (l : Λ)
    (hcost : A.divisor * (A.base l + (top / 2) * C.slope (k l) - ζ) ≤
      W.C.cost (Calibration.plain A.c A.Φ A.typed (A.T l) (top / 2))) :
    -ζ ≤ Packets.error W A l (C.slope (k l)) (top / 2) := by
  have hdiv_eq : A.divisor = (b : ℝ) * (Fintype.card (Fin G → Fin n) : ℝ) * A.ω := rfl
  have h1 : A.base l + (top / 2) * C.slope (k l) - ζ ≤
      W.C.cost (Calibration.plain A.c A.Φ A.typed (A.T l) (top / 2)) / A.divisor :=
    (le_div_iff₀ hdiv).mpr (by simpa [mul_comm] using hcost)
  unfold Packets.error
  rw [← hdiv_eq]
  linarith

theorem packetsError_midpoint_of_calibration {K Λ : Type} [Field K] [NumberField K]
    [Profiles] {G n b : ℕ} {J : Cone.Sector} (W : WindowPrice.System K)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J) (hc_eq : ∀ u, c u = Cut.full J)
    (U : Page K (Fin G → Fin n) b J)
    {α β σ : Type} (C : Menu K α β σ G n) (k : Λ → ℕ) (top ω base0 ζ : ℝ)
    [NeZero b] [NeZero n] (hω : 0 < ω) (l : Λ)
    (hcal : Joint.scale G n b ω *
        (base0 + (top / 2) * C.slope 1 + (top / 2) * Packets.prefixRate K (k l) - ζ) ≤
      U.calibration W (k l) (top / 2) top) :
    -ζ ≤ Packets.error W (packet c hc U k top ω (fun m => base0 + top * Packets.prefixRate K (k m)))
      l (C.slope (k l)) (top / 2) := by
  let A := packet c hc U k top ω (fun m => base0 + top * Packets.prefixRate K (k m))
  have hne_fin : Nonempty (Fin G → Fin n) := ⟨fun _ => ⟨0, NeZero.pos n⟩⟩
  have hdiv : 0 < A.divisor := by
    change 0 < (b : ℝ) * (Fintype.card (Fin G → Fin n) : ℝ) * ω
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos b))
      (Nat.cast_pos.mpr Fintype.card_pos)) hω
  refine packetsError_midpoint_of_cost W A C k top ζ hdiv l ?_
  rw [plain_packet_full_eq_tray c hc hc_eq U k top ω _ l (top / 2)]
  have hcal' : U.base + Joint.scale G n b ω *
      (base0 + (top / 2) * C.slope 1 + (top / 2) * Packets.prefixRate K (k l) - ζ) ≤
      W.C.cost (U.marker + Prior.tray (U.typed.post Prior.flat) 0 (top / 2) +
        Prior.tray (U.typed.post Prior.flat) (k l) top) := by
    unfold Page.calibration at hcal
    linarith
  have hdiv_eq : A.divisor = Joint.scale G n b ω := rfl
  have hscale_ne : Joint.scale G n b ω ≠ 0 := by rw [← hdiv_eq]; exact hdiv.ne'
  have hbase_eq : A.base l + (top / 2) * C.slope (k l) - ζ =
      U.base / Joint.scale G n b ω +
        (base0 + (top / 2) * C.slope 1 + (top / 2) * Packets.prefixRate K (k l) - ζ) := by
    change U.base / Joint.scale G n b ω + (base0 + top * Packets.prefixRate K (k l)) +
      (top / 2) * C.slope (k l) - ζ = _
    rw [menu_slope_eq_one_sub_prefixRate]
    ring
  rw [hdiv_eq, hbase_eq, mul_add, mul_div_cancel₀ _ hscale_ne]
  exact hcal'

/-- Packet-level midpoint lower bound via `Prior.calibrated` (`ScalarFramePriorTray.lean:36`),
requiring neither `Factory.run` nor `Trial.physical`. Works directly for deterministic
`Env.pi` packets `P' (fun _ => none)` once an opening test `S` lower-bounded at `top` is supplied. -/
theorem packetsError_midpoint_of_calibrated {K Λ Q₀ : Type} [Field K] [NumberField K]
    [Profiles] [AddCommGroup Q₀] [Finite Q₀]
    {G n b : ℕ} {J : Cone.Sector} (W : WindowPrice.System K)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J) (hc_eq : ∀ u, c u = Cut.full J)
    (U : Page K (Fin G → Fin n) b J)
    {α β σ : Type} (C : Menu K α β σ G n) (k : Λ → ℕ) (top ω base0 ζ : ℝ)
    [NeZero b] [NeZero n] (hω : 0 < ω) (htop : 0 ≤ top) (hJ : J.mass = ω)
    (l : Λ) [NeZero (k l)]
    (f : ((Fin G → Fin n) × Fin b → 𝓞 K) → Q₀)
    (φ : Q₀ →+ ((Fin G → Fin n) × Fin b → ModO K (k l)))
    (hp : Function.Surjective φ)
    (he : ∀ z i, φ (f z) i = modO (k l) (z i))
    (S : WindowPrice.Test K U.env)
    (hs : ∀ L : ScaledModel W.v₀ 0,
      S.read L ≤ U.marker.read L ⊔ Read.tap (Cone.up top) (fun _ => f ∘ (Prior.flat ∘ U.value)))
    {b_low : ℝ}
    (hS : b_low + J.mass * top * Real.log (Nat.card Q₀) ≤ W.C.cost S)
    (hmarg : U.base + Joint.scale G n b ω * (base0 + (top / 2) * C.slope 1 - ζ) ≤
      b_low + ω * (top / 2) * Real.log (Nat.card Q₀)) :
    -ζ ≤ Packets.error W (packet c hc U k top ω (fun m => base0 + top * Packets.prefixRate K (k m)))
      l (C.slope (k l)) (top / 2) := by
  refine packetsError_midpoint_of_calibration W c hc hc_eq U C k top ω base0 ζ hω l ?_
  have hcal := Prior.calibrated (U.typed.post Prior.flat) W f φ hp he
    (show top / 2 ≤ top by linarith) U.marker S hs hS
  have hlog : Real.log (Nat.card ((Fin G → Fin n) × Fin b → ModO K (k l))) =
      (Fintype.card (Fin G → Fin n) : ℝ) * (b : ℝ) *
        (Module.finrank ℚ K : ℝ) * Real.log (k l : ℝ) := log_card_fun_modO
  have hrate : J.mass * ((top - top / 2) *
      Real.log (Nat.card ((Fin G → Fin n) × Fin b → ModO K (k l)))) =
      Joint.scale G n b ω * ((top / 2) * Packets.prefixRate K (k l)) := by
    rw [hlog, show top - top / 2 = top / 2 by ring, hJ, mul_left_comm,
      ← scale_mul_prefixRate_eq G n b ω (k l)]
    ring
  unfold Page.calibration
  have hcal' : b_low + J.mass * ((top / 2) * Real.log (Nat.card Q₀)) +
      Joint.scale G n b ω * ((top / 2) * Packets.prefixRate K (k l)) ≤
      W.C.cost (U.marker + Prior.tray (U.typed.post Prior.flat) 0 (top / 2) +
        Prior.tray (U.typed.post Prior.flat) (k l) top) := by
    calc
      b_low + J.mass * ((top / 2) * Real.log (Nat.card Q₀)) +
          Joint.scale G n b ω * ((top / 2) * Packets.prefixRate K (k l))
        = b_low + J.mass * ((top / 2) * Real.log (Nat.card Q₀) +
            (top - top / 2) * Real.log (Nat.card ((Fin G → Fin n) × Fin b → ModO K (k l)))) := by
          rw [← hrate]; ring
      _ ≤ W.C.cost (U.marker + Prior.tray (U.typed.post Prior.flat) 0 (top / 2) +
            Prior.tray (U.typed.post Prior.flat) (k l) top) := hcal
  rw [hJ] at hcal'
  linarith [mul_add (Joint.scale G n b ω) (base0 + (top / 2) * C.slope 1 - ζ)
    ((top / 2) * Packets.prefixRate K (k l))]

/-- Deterministic `Env.pi` coordinate-wise packet midpoint lower bound via `opening_cost_pi`
(`UpFinalOpenGood.lean`) and `Prior.calibrated`, completely bypassing `Factory.run`. -/
theorem packetsError_pi_midpoint_of_openings {K Λ ι Q₀ : Type} [Field K] [NumberField K]
    [Profiles] [Bose] [Degree.SegreTheory]
    [Fintype ι] [AddCommGroup Q₀] [Finite Q₀]
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A_coord : ∀ i, Cone.Env (X i)}
    {G n b : ℕ} {J : Cone.Sector} (W : WindowPrice.System K)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J) (hc_eq : ∀ u, c u = Cut.full J)
    (value : (∀ i, X i) → (Fin G → Fin n) → Shadow.Vec K b)
    (typed : (Env.pi A_coord).Typed J value)
    (marker : WindowPrice.Test K (Env.pi A_coord))
    (base_U : ℝ)
    {α β σ : Type} (C : Menu K α β σ G n) (k : Λ → ℕ) (top ω base0 ζ : ℝ)
    [NeZero b] [NeZero n] (hω : 0 < ω) (htop : 0 ≤ top) (hJ : J.mass = ω)
    (l : Λ) [NeZero (k l)]
    (f : ((Fin G → Fin n) × Fin b → 𝓞 K) → Q₀)
    (φ : Q₀ →+ ((Fin G → Fin n) × Fin b → ModO K (k l)))
    (hp : Function.Surjective φ)
    (he : ∀ z i, φ (f z) i = modO (k l) (z i))
    (t_coord : ∀ i, WindowPrice.Test K (A_coord i))
    (a_coord : ι → ℝ)
    (hopen : ∀ i, Opening W (t_coord i) (a_coord i))
    (hs : ∀ L : ScaledModel W.v₀ 0,
      (testPi t_coord).read L ≤
        marker.read L ⊔ Read.tap (Cone.up top) (fun _ => f ∘ (Prior.flat ∘ value)))
    (hb_pi : ω * top * Real.log (Nat.card Q₀) ≤ ∑ i, a_coord i)
    (hmarg : base_U + Joint.scale G n b ω * (base0 + (top / 2) * C.slope 1 - ζ) ≤
      ω * (top / 2) * Real.log (Nat.card Q₀)) :
    let U : Page K (Fin G → Fin n) b J :=
      { Ω := ∀ i, X i, fin := inferInstance, ne := inferInstance, env := Env.pi A_coord,
        value := value, typed := typed, marker := marker, base := base_U };
    -ζ ≤ Packets.error W (packet c hc U k top ω (fun m => base0 + top * Packets.prefixRate K (k m)))
      l (C.slope (k l)) (top / 2) := by
  intro U
  have hpi : ∑ i, a_coord i ≤ W.C.cost (testPi t_coord) :=
    opening_cost_pi W t_coord a_coord hopen
  have hS : (0 : ℝ) + J.mass * top * Real.log (Nat.card Q₀) ≤ W.C.cost (testPi t_coord) := by
    rw [zero_add, hJ]
    exact hb_pi.trans hpi
  exact packetsError_midpoint_of_calibrated W c hc hc_eq U C k top ω base0 ζ hω htop hJ l
    f φ hp he (testPi t_coord) hs hS (by simpa using hmarg)

/-- Deterministic `Env.pi` coordinate-wise packet midpoint lower bound from per-coordinate
`GoodOpening` certificates (`net_pi_of_goodOpening`), completely bypassing `Factory.run`. -/
theorem packetsError_pi_midpoint_of_goodOpenings {K Λ ι Q₀ : Type} [Field K] [NumberField K]
    [Profiles] [Bose] [Degree.SegreTheory]
    [Fintype ι] [AddCommGroup Q₀] [Finite Q₀]
    {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] {A_coord : ∀ i, Cone.Env (Y i)}
    (P : ∀ i, Shadow.Stage K (A_coord i))
    {G n b : ℕ} {J : Cone.Sector} (W : WindowPrice.System K)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J) (hc_eq : ∀ u, c u = Cut.full J)
    (value : (∀ i, (P i).Y) → (Fin G → Fin n) → Shadow.Vec K b)
    (typed : (Env.pi fun i => (P i).env).Typed J value)
    (marker : WindowPrice.Test K (Env.pi fun i => (P i).env))
    (base_U : ℝ)
    {α β σ : Type} (C : Menu K α β σ G n) (k : Λ → ℕ) (top ω base0 ζ s_open : ℝ)
    [NeZero b] [NeZero n] (hω : 0 < ω) (htop : 0 ≤ top) (hJ : J.mass = ω)
    (l : Λ) [NeZero (k l)]
    (f : ((Fin G → Fin n) × Fin b → 𝓞 K) → Q₀)
    (φ : Q₀ →+ ((Fin G → Fin n) × Fin b → ModO K (k l)))
    (hp : Function.Surjective φ)
    (he : ∀ z i, φ (f z) i = modO (k l) (z i))
    (t_coord : ∀ i, WindowPrice.Test K (P i).env)
    (M_coord ε_coord : ι → ℝ)
    (hgood : ∀ i, GoodOpening W (P i) (t_coord i) s_open (M_coord i) (ε_coord i))
    (hs : ∀ L : ScaledModel W.v₀ 0,
      (testPi t_coord).read L ≤
        marker.read L ⊔ Read.tap (Cone.up top) (fun _ => f ∘ (Prior.flat ∘ value)))
    (hb_pi : ω * top * Real.log (Nat.card Q₀) ≤ ∑ i, ((P i).base + M_coord i - ε_coord i))
    (hmarg : base_U + Joint.scale G n b ω * (base0 + (top / 2) * C.slope 1 - ζ) ≤
      ω * (top / 2) * Real.log (Nat.card Q₀)) :
    let U : Page K (Fin G → Fin n) b J :=
      { Ω := ∀ i, (P i).Y, fin := inferInstance, ne := inferInstance,
        env := Env.pi fun i => (P i).env,
        value := value, typed := typed, marker := marker, base := base_U };
    -ζ ≤ Packets.error W (packet c hc U k top ω (fun m => base0 + top * Packets.prefixRate K (k m)))
      l (C.slope (k l)) (top / 2) :=
  packetsError_pi_midpoint_of_openings W c hc hc_eq value typed marker base_U
    C k top ω base0 ζ hω htop hJ l f φ hp he t_coord
    (fun i => (P i).base + M_coord i - ε_coord i) (fun i => (hgood i).opening) hs hb_pi hmarg

/-- Reindex the row-index type `Q` of a `Prior.Page` along an equivalence `Q' ≃ Q`. -/
def reindexPage {K Q Q' : Type} [Field K] [NumberField K] [Fintype Q] [Fintype Q']
    {n : ℕ} {J : Cone.Sector} (e : Q' ≃ Q) (p : Page K Q n J) : Page K Q' n J where
  Ω := p.Ω
  fin := p.fin
  ne := p.ne
  env := p.env
  value := fun ω q => p.value ω (e q)
  typed := fun _ _ h => funext fun q => congrFun (p.typed h) (e q)
  marker := p.marker
  base := p.base

/-- Deterministic `Env.pi` product `Prior.Page` built from `poolKit_startPage` over any finite
index type `Q'`, bypassing `Factory.run` completely. -/
def poolKit_pi_page {K Q' : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Fintype Q']
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z b d : ℕ} {C ε₀ : ℝ} (r : Pool.Kit T v J Z b d C ε₀)
    (l : Erdos137.Up.Leaves J Z) (a₀ b₀ : ℕ) (S : Cone.Sector) :
    Page K Q' b S :=
  reindexPage (Equiv.prodPUnit Q').symm (pagePi fun _ : Q' => poolKit_startPage r l a₀ b₀ S)

theorem poolKit_pi_page_marker_zero {K Q' : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype Q'] {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z b d : ℕ} {C ε₀ : ℝ} (r : Pool.Kit T v J Z b d C ε₀)
    (l : Erdos137.Up.Leaves J Z) (a₀ b₀ : ℕ) (S : Cone.Sector) :
    (poolKit_pi_page (Q' := Q') r l a₀ b₀ S).marker = 0 := by
  change testPi (fun _ : Q' => (poolKit_startPage r l a₀ b₀ S).marker) = 0
  have hm : (poolKit_startPage r l a₀ b₀ S).marker = 0 := by
    change (WindowPrice.Test.pull _) 0 + 0 = 0
    simp
  simp [testPi, hm]

theorem poolKit_pi_page_base_zero {K Q' : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype Q'] {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z b d : ℕ} {C ε₀ : ℝ} (r : Pool.Kit T v J Z b d C ε₀)
    (l : Erdos137.Up.Leaves J Z) (a₀ b₀ : ℕ) (S : Cone.Sector) :
    (poolKit_pi_page (Q' := Q') r l a₀ b₀ S).base = 0 := by
  change ∑ _ : Q', (poolKit_startPage r l a₀ b₀ S).base = 0
  have hb : (poolKit_startPage r l a₀ b₀ S).base = 0 := by
    have : Finite (Pool.Kit.Symbols (d := d) l v T b a₀ b₀) := poolKit_symbols_finite (d := d) l a₀ b₀
    have : Nonempty (Pool.Kit.Symbols (d := d) l v T b a₀ b₀) := ⟨0⟩
    change (poolKit_singleLeaf_fleet r l a₀ b₀ S).work.base + 0 = 0
    simp [poolKit_singleLeaf_fleet, Shadow.Stage.start]
  simp [hb]

theorem poolKit_pi_page_outputs_eq {K Q' : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype Q'] {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z b d : ℕ} {C ε₀ : ℝ} (r : Pool.Kit T v J Z b d C ε₀)
    (l : Erdos137.Up.Leaves J Z) (a₀ b₀ : ℕ) (S : Cone.Sector)
    (uMod : Fin b → ℕ) (H : ℝ) :
    Prior.outputs (Context.ask K Q' b S uMod H)
        (poolKit_pi_page (Q' := Q') r l a₀ b₀ S).typed =
      testPi (fun _ : Q' =>
        Prior.outputs (Context.ask K PUnit.{1} b S uMod H)
          (poolKit_startPage r l a₀ b₀ S).typed) := by
  have : Finite (Pool.Kit.Symbols (d := d) l v T b a₀ b₀) := poolKit_symbols_finite (d := d) l a₀ b₀
  have : Nonempty (Pool.Kit.Symbols (d := d) l v T b a₀ b₀) := ⟨0⟩
  unfold Prior.outputs testPi
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_sum, Fintype.sum_prod_type, @Finset.univ_unique PUnit.{1}, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = (WindowPrice.Test.pull (localPi (fun _ : Q' => (poolKit_startPage r l a₀ b₀ S).env) q))
    (WindowPrice.Test.tap _ H)
  have hpull : ∀ {X Y : Type} {A : Cone.Env X} {E : Cone.Env Y} {f : Y → X} (hf : E.Local A f)
      (tp : Tap K A) (t : ℝ),
      (WindowPrice.Test.pull hf) (WindowPrice.Test.tap tp t) = WindowPrice.Test.tap (tp.pull hf) t :=
    fun _ _ _ => rfl
  rw [hpull]
  exact congrArg (fun z => WindowPrice.Test.run (.tap z) H) (Tap.ext rfl rfl rfl)

/-- Deterministic `Env.pi` product net lower bound on `poolKit_pi_page` without `Factory.run`. -/
theorem poolKit_pi_page_net {K Q' : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory] [Fintype Q']
    (B₀ : WindowPrice.System K)
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z b d : ℕ} {C ε₀ : ℝ} (r : Pool.Kit T v J Z b d C ε₀)
    (l : Erdos137.Up.Leaves J Z) {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (S : Cone.Sector) {s H : ℝ} (hH : 0 ≤ H)
    (hs : ∀ i : Pool.Places T, 2 * H * (Pool.Kit.extent l T b d a₀ b₀ i : ℝ) ≤ s) :
    let uQ := Context.ask K Q' b S (poolKit_uMod T v J Z b d a₀ b₀ l) H
    let p₀ := poolKit_pi_page (Q' := Q') r l a₀ b₀ S
    S.mass * H * Real.log (Nat.card (Q' → r.ctx.Global r.hn (Pool.Kit.extent l T b d a₀ b₀))) ≤
      p₀.net B₀ uQ := by
  intro uQ p₀
  have : Finite (Pool.Kit.Symbols (d := d) l v T b a₀ b₀) := poolKit_symbols_finite (d := d) l a₀ b₀
  have : Nonempty (Pool.Kit.Symbols (d := d) l v T b a₀ b₀) := ⟨0⟩
  let uMod := poolKit_uMod T v J Z b d a₀ b₀ l
  let p_coord := poolKit_startPage r l a₀ b₀ S
  let uQ_coord := Context.ask K PUnit.{1} b S uMod H
  have hnet_coord : S.mass * H * r.ctx.logSize (Pool.Kit.extent l T b d a₀ b₀) ≤
      p_coord.net B₀ uQ_coord :=
    poolKit_initial_net B₀ r l ha₀ hb₀ S hH hs
  have hp0_m : p₀.marker = 0 := poolKit_pi_page_marker_zero r l a₀ b₀ S
  have hp0_b : p₀.base = 0 := poolKit_pi_page_base_zero r l a₀ b₀ S
  have hpc_m : p_coord.marker = 0 := by
    change (WindowPrice.Test.pull _) 0 + 0 = 0
    simp
  have hpc_b : p_coord.base = 0 := by
    change (poolKit_singleLeaf_fleet r l a₀ b₀ S).work.base + 0 = 0
    simp [poolKit_singleLeaf_fleet, Shadow.Stage.start]
  have hsum :
      ∑ _ : Q', (S.mass * H * r.ctx.logSize (Pool.Kit.extent l T b d a₀ b₀)) ≤
        p₀.net B₀ uQ := by
    unfold Page.net
    have harg : p₀.marker + Prior.outputs uQ p₀.typed =
        testPi (fun _ : Q' => Prior.outputs uQ_coord p_coord.typed) := by
      rw [hp0_m, zero_add]
      exact poolKit_pi_page_outputs_eq (Q' := Q') r l a₀ b₀ S uMod H
    have hcost_pi :
        B₀.C.cost (p₀.marker + Prior.outputs uQ p₀.typed) =
          ∑ _ : Q', B₀.C.cost (Prior.outputs uQ_coord p_coord.typed) := by
      calc B₀.C.cost (p₀.marker + Prior.outputs uQ p₀.typed)
          = @WindowPrice.TestPrice.cost K _ B₀.C p₀.Ω p₀.fin p₀.ne p₀.env
              (testPi (fun _ : Q' => Prior.outputs uQ_coord p_coord.typed)) :=
            congrArg (@WindowPrice.TestPrice.cost K _ B₀.C p₀.Ω p₀.fin p₀.ne p₀.env) harg
        _ = B₀.C.cost (testPi (fun _ : Q' => Prior.outputs uQ_coord p_coord.typed)) := rfl
        _ = ∑ _ : Q', B₀.C.cost (Prior.outputs uQ_coord p_coord.typed) :=
            cost_testPi B₀ (fun _ : Q' => Prior.outputs uQ_coord p_coord.typed)
    rw [hp0_b, sub_zero, hcost_pi]
    refine Finset.sum_le_sum fun _ _ => ?_
    have hnet' := hnet_coord
    unfold Page.net at hnet'
    rw [hpc_m, hpc_b, zero_add, sub_zero] at hnet'
    exact hnet'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [Context.card_all r.ctx r.hn (Pool.Kit.extent l T b d a₀ b₀) Q']
  calc
    S.mass * H * ((Fintype.card Q' : ℝ) * r.ctx.logSize (Pool.Kit.extent l T b d a₀ b₀))
      = (Fintype.card Q' : ℝ) * (S.mass * H * r.ctx.logSize (Pool.Kit.extent l T b d a₀ b₀)) := by ring
    _ ≤ p₀.net B₀ uQ := hsum

/-- Fully concrete deterministic `Env.pi` midpoint lower bound for `Pool.Kit` product packets
`P' (fun _ => none)` bypassing `Factory.run` and requiring no external `Route`. -/
theorem packetsError_pi_midpoint_of_poolKit {K Λ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z G n b d : ℕ} {C₀ ε₀ : ℝ} (r : Pool.Kit T v J Z b d C₀ ε₀)
    (l₀ : Erdos137.Up.Leaves J Z) {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (W : WindowPrice.System K) (S : Cone.Sector)
    {α β σ : Type} (C : Menu K α β σ G n) (k : Λ → ℕ) (top base0 ζ s_open : ℝ)
    [NeZero b] [NeZero n] (hS : 0 < S.mass) (htop : 0 ≤ top)
    (hs : ∀ i : Pool.Places T, 2 * top * (Pool.Kit.extent l₀ T b d a₀ b₀ i : ℝ) ≤ s_open)
    (l : Λ) [NeZero (k l)]
    (hm_div : ∀ j : Fin b, k l ∣ poolKit_uMod T v J Z b d a₀ b₀ l₀ j)
    (hmarg : Joint.scale G n b S.mass * (base0 + (top / 2) * C.slope 1 - ζ) ≤
      S.mass * (top / 2) *
        ((Fintype.card (Fin G → Fin n) : ℝ) * r.ctx.logSize (Pool.Kit.extent l₀ T b d a₀ b₀))) :
    -ζ ≤ Packets.error W
      (packet (fun _ => Cut.full S) (fun _ => le_rfl)
        (poolKit_pi_page (Q' := Fin G → Fin n) r l₀ a₀ b₀ S) k top S.mass
        (fun m => base0 + top * Packets.prefixRate K (k m)))
      l (C.slope (k l)) (top / 2) := by
  let ext := Pool.Kit.extent l₀ T b d a₀ b₀
  let uMod := poolKit_uMod T v J Z b d a₀ b₀ l₀
  let p₀ := poolKit_pi_page (Q' := Fin G → Fin n) r l₀ a₀ b₀ S
  let uQ := Context.ask K (Fin G → Fin n) b S uMod top
  have hm : r.ctx.Moduli ext uMod :=
    Pool.valid r.closed r.he r.hf r.label_eq (Pool.count l₀ * a₀) (Pool.count l₀ * b₀)
      (poolKit_count_d_le r l₀)
  have hu_ne : ∀ j : Fin b, uMod j ≠ 0 := fun j => (Pool.width_pos j).ne'
  have : Finite (r.ctx.Global r.hn ext) := r.ctx.finite r.hn ext
  obtain ⟨φ, hφ, hφ_eq⟩ := r.ctx.first r.hn ext hm hm_div (Fin G → Fin n)
  let unflat : ((Fin G → Fin n) × Fin b → 𝓞 K) → ((Fin G → Fin n) → Shadow.Vec K b) :=
    fun z q j => z (q, j)
  let f_flat : ((Fin G → Fin n) × Fin b → 𝓞 K) → ((Fin G → Fin n) → r.ctx.Global r.hn ext) :=
    fun z => r.ctx.all r.hn ext (Fin G → Fin n) (unflat z)
  have hφ_flat : ∀ z i, φ (f_flat z) i = modO (k l) (z i) := fun z i => hφ_eq (unflat z) i
  have hf_eq : f_flat ∘ (Prior.flat ∘ p₀.value) = r.ctx.all r.hn ext (Fin G → Fin n) ∘ p₀.value := rfl
  have hnet := poolKit_pi_page_net (Q' := Fin G → Fin n) W r l₀ ha₀ hb₀ S htop hs
  have hp0_m : p₀.marker = 0 := poolKit_pi_page_marker_zero r l₀ a₀ b₀ S
  have hp0_b : p₀.base = 0 := poolKit_pi_page_base_zero r l₀ a₀ b₀ S
  have hS_cost : (0 : ℝ) + S.mass * top * Real.log (Nat.card ((Fin G → Fin n) → r.ctx.Global r.hn ext)) ≤
      W.C.cost (p₀.marker + Prior.outputs uQ p₀.typed) := by
    dsimp only [uQ, p₀] at hnet ⊢
    unfold Page.net at hnet
    rw [hp0_b, sub_zero] at hnet
    simpa [zero_add] using hnet
  have hread : ∀ L : ScaledModel W.v₀ 0,
      (p₀.marker + Prior.outputs uQ p₀.typed).read L ≤
        p₀.marker.read L ⊔
          Read.tap (Cone.up top) (fun _ => f_flat ∘ (Prior.flat ∘ p₀.value)) := by
    intro L
    rw [Test.read_add, hp0_m, Test.read_zero, bot_sup_eq, bot_sup_eq, hf_eq]
    exact coded_le p₀.typed (r.ctx.all r.hn ext (Fin G → Fin n)) uQ (r.ctx.coded r.hn ext hm hu_ne)
  refine packetsError_midpoint_of_calibrated W (fun _ => Cut.full S) (fun _ => le_rfl) (fun _ => rfl)
    p₀ C k top S.mass base0 ζ hS htop rfl l f_flat φ hφ hφ_flat
    (p₀.marker + Prior.outputs uQ p₀.typed) hread hS_cost ?_
  rw [hp0_b, Context.card_all]
  simpa [zero_add] using hmarg

/-! ### Part 3: Concrete `Plan.LowerStart` (`UpTensorJoinSelect.lean:23`) -/

/-- General `Plan.LowerStart` constructor from a calibration lower bound on `L.snapshot (fun _ => none)`. -/
theorem plan_lowerStart_of_calibration {K Λ σ : Type} [Field K] [NumberField K]
    [Profiles] {G n b : ℕ} [NeZero b] [NeZero n] {top : ℝ} (L : Plan K σ G n b top)
    {α β : Type} (C : Menu K α β σ G n) (k : Λ → ℕ) (base : History G σ → ℝ)
    (W : WindowPrice.System K) (ζ : ℝ)
    (hc_eq : ∀ u, L.c u = Cut.full L.J)
    (hcal : ∀ l, Joint.scale G n b L.ω *
        (base (fun _ => none) + (top / 2) * C.slope 1 +
          (top / 2) * Packets.prefixRate K (k l) - ζ) ≤
      (L.snapshot (fun _ => none)).calibration W (k l) (top / 2) top) :
    L.LowerStart k base W C ζ := by
  intro l
  exact packetsError_midpoint_of_calibration W L.c L.hc hc_eq (L.snapshot (fun _ => none))
    C k top L.ω (base (fun _ => none)) ζ L.pos l (hcal l)

/-- Concrete `Plan.LowerStart` constructor for an unmarked initial tape `L.init = Output.blank f hf L.t`,
applying `Context.carry_full` (`ScalarFrameCarryEnd.lean:29`) with `Jets.lower K (Jets.prisms K)`. -/
theorem plan_lowerStart_of_carry_full {K Λ σ I_c : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory] [Fintype I_c]
    {G n b : ℕ} {top : ℝ} (L : Plan K σ G n b top) [NeZero b] [NeZero n]
    {α β : Type} (C : Menu K α β σ G n) (k : Λ → ℕ) (base : History G σ → ℝ)
    (W : WindowPrice.System K) (ζ : ℝ)
    {X : Type} [Finite X] [Nonempty X] {A : Cone.Env X}
    (f : L.ι → X → 𝓞 K) (hf : ∀ j, A.Typed (L.S j) (f j))
    (hinit : L.init = Output.blank f hf L.t)
    (hc_eq : ∀ u, L.c u = Cut.full L.J)
    (hmass : L.J.mass = L.ω)
    (ctx : Context K I_c) (D : I_c → ℕ) (uMod : Fin b → ℕ)
    (hm : ctx.Moduli D uMod) (hu_ne : ∀ j, uMod j ≠ 0)
    (htop : top / 2 ≤ top)
    (hk_ne : ∀ l, NeZero (k l))
    (hm_all : ∀ l i, k l ∣ uMod i)
    (b_loss a_route : ℝ)
    (hroute : Prior.Route W (Context.ask K (Fin G → Fin n) b L.J uMod top)
      (Prior.page (L.F.run (Alphabet.typedBefore L.S f hf L.p L.hs)) 0 0)
      (Prior.page (L.F.run (Alphabet.typedBefore L.S f hf L.p L.hs)) 0 0) a_route)
    (hopen :
      let p₀ := Prior.page (L.F.run (Alphabet.typedBefore L.S f hf L.p L.hs)) 0 0
      Opening W (p₀.marker + Prior.outputs (Context.ask K (Fin G → Fin n) b L.J uMod top) p₀.typed)
        (p₀.base + L.J.mass * top * (↑(Fintype.card (Fin G → Fin n)) * ctx.logSize D) - b_loss))
    (hmarg : Joint.scale G n b L.ω * (base (fun _ => none) + (top / 2) * C.slope 1 - ζ) +
        (b_loss + a_route) ≤
      L.ω * ((top / 2) * (↑(Fintype.card (Fin G → Fin n)) * ctx.logSize D))) :
    L.LowerStart k base W C ζ := by
  let p₀ := Prior.page (L.F.run (Alphabet.typedBefore L.S f hf L.p L.hs)) 0 0
  have hsnap : L.snapshot (fun _ => none) = p₀ := snapshot_blank L f hf hinit
  refine plan_lowerStart_of_calibration L C k base W ζ hc_eq fun l => ?_
  have : NeZero (k l) := hk_ne l
  have hb_pos : 0 < b := NeZero.pos b
  have hcf := ctx.carry_full hb_pos D (Q := Fin G → Fin n) (J := L.J) (u := uMod) (m := k l)
    (B := W) (p := p₀) (w := p₀) (a := a_route) (b := b_loss) (α := top / 2) (β := top)
    (Jets.lower K (Jets.prisms K)) hm hu_ne (hm_all l) htop hroute hopen
  rw [hmass] at hcf
  rw [hsnap]
  have hrate : L.ω * ((top - top / 2) * (↑(Fintype.card (Fin G → Fin n)) * ↑b *
      ↑(Module.finrank ℚ K) * Real.log ↑(k l))) =
      Joint.scale G n b L.ω * ((top / 2) * Packets.prefixRate K (k l)) := by
    rw [prefixRate_eq_finrank_mul_log, Joint.scale]
    ring
  rw [mul_add, hrate] at hcf
  linarith [mul_add (Joint.scale G n b L.ω) (base (fun _ => none) + (top / 2) * C.slope 1 - ζ)
    ((top / 2) * Packets.prefixRate K (k l))]

/-- Concrete `Plan.LowerStart` constructor for an unmarked initial tape `Output.blank`
specialized to `Pool.Kit` encoding via `Context.carry_full` and `Route.start`. -/
theorem plan_lowerStart_of_poolKit {K Λ σ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory]
    {G n b : ℕ} {top : ℝ} (L : Plan K σ G n b top) [NeZero b] [NeZero n]
    {α β : Type} (C : Menu K α β σ G n) (k : Λ → ℕ) (base : History G σ → ℝ)
    (W : WindowPrice.System K) (ζ : ℝ)
    {X : Type} [Finite X] [Nonempty X] {A : Cone.Env X}
    (f : L.ι → X → 𝓞 K) (hf : ∀ j, A.Typed (L.S j) (f j))
    (hinit : L.init = Output.blank f hf L.t)
    (hc_eq : ∀ u, L.c u = Cut.full L.J)
    (hmass : L.J.mass = L.ω)
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z d : ℕ} {C₀ ε₀ : ℝ} (r : Pool.Kit T v J₀ Z b d C₀ ε₀)
    (l₀ : Erdos137.Up.Leaves J₀ Z) (a₀ b₀ : ℕ)
    (htop : 0 ≤ top)
    (hk_ne : ∀ l, NeZero (k l))
    (hm_all : ∀ l i, k l ∣ poolKit_uMod T v J₀ Z b d a₀ b₀ l₀ i)
    (b_loss : ℝ)
    (hopen :
      let p₀ := Prior.page (L.F.run (Alphabet.typedBefore L.S f hf L.p L.hs)) 0 0
      Opening W
        (p₀.marker + Prior.outputs (Context.ask K (Fin G → Fin n) b L.J
          (poolKit_uMod T v J₀ Z b d a₀ b₀ l₀) top) p₀.typed)
        (p₀.base + L.J.mass * top *
          (↑(Fintype.card (Fin G → Fin n)) * r.ctx.logSize (Pool.Kit.extent l₀ T b d a₀ b₀)) - b_loss))
    (hmarg : Joint.scale G n b L.ω * (base (fun _ => none) + (top / 2) * C.slope 1 - ζ) + b_loss ≤
      L.ω * ((top / 2) *
        (↑(Fintype.card (Fin G → Fin n)) * r.ctx.logSize (Pool.Kit.extent l₀ T b d a₀ b₀)))) :
    L.LowerStart k base W C ζ := by
  let ext := Pool.Kit.extent l₀ T b d a₀ b₀
  let uMod := poolKit_uMod T v J₀ Z b d a₀ b₀ l₀
  have hm : r.ctx.Moduli ext uMod :=
    Pool.valid r.closed r.he r.hf r.label_eq (Pool.count l₀ * a₀) (Pool.count l₀ * b₀)
      (poolKit_count_d_le r l₀)
  have hu_ne : ∀ j : Fin b, uMod j ≠ 0 := fun j => (Pool.width_pos j).ne'
  let p₀ := Prior.page (L.F.run (Alphabet.typedBefore L.S f hf L.p L.hs)) 0 0
  have hsnap : L.snapshot (fun _ => none) = p₀ := snapshot_blank L f hf hinit
  refine plan_lowerStart_of_calibration L C k base W ζ hc_eq fun l => ?_
  have : NeZero (k l) := hk_ne l
  have hb_pos : 0 < b := NeZero.pos b
  have hcf := r.ctx.carry_full hb_pos ext (Q := Fin G → Fin n) (J := L.J) (u := uMod) (m := k l)
    (B := W) (p := p₀) (w := p₀) (a := 0) (b := b_loss) (α := top / 2) (β := top)
    (Jets.lower K (Jets.prisms K)) hm hu_ne (hm_all l) (show top / 2 ≤ top by linarith)
    (Prior.Route.start p₀) hopen
  rw [hmass] at hcf
  rw [hsnap]
  have hrate : L.ω * ((top - top / 2) * (↑(Fintype.card (Fin G → Fin n)) * ↑b *
      ↑(Module.finrank ℚ K) * Real.log ↑(k l))) =
      Joint.scale G n b L.ω * ((top / 2) * Packets.prefixRate K (k l)) := by
    rw [prefixRate_eq_finrank_mul_log, Joint.scale]
    ring
  rw [mul_add, hrate] at hcf
  linarith [mul_add (Joint.scale G n b L.ω) (base (fun _ => none) + (top / 2) * C.slope 1 - ζ)
    ((top / 2) * Packets.prefixRate K (k l))]

/-! ### Part 4: Concrete `Sheet.Seed.start` (`UpChebPriceFinish.lean:102`) & `root` Constructors -/

theorem sheet_seed_start_of_opening {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M : ℕ} [IsGalois ℚ E] [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, Erdos137.Up.LeafData hζ t X Z (V i) (fee i)}
    {A : Erdos137.Up.Arrangement hζ V U fee D} [Profiles] [Bose] [Degree.SegreTheory]
    (S : Sheet A G) (W : WindowPrice.System E)
    {queries Q : Type} [Fintype queries] [Finite Q]
    (r : queries → Query E (S.B.J × I → Vec E (Erdos137.Up.Calendar.batch G)) S.J)
    (root : Page E (S.B.J × I) (Erdos137.Up.Calendar.batch G) S.J) (ε : ℝ)
    (hopen : Opening W (root.marker + Prior.outputs r root.typed)
      (root.base + S.J.mass * (G : ℝ) ^ 250 * Real.log (Nat.card Q) - ε)) :
    S.J.mass * (G : ℝ) ^ 250 * Real.log (Nat.card Q) ≤ root.net W r + ε := by
  unfold Page.net
  linarith [hopen.price]

theorem sheet_seed_start_of_goodOpening {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M : ℕ} [IsGalois ℚ E] [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, Erdos137.Up.LeafData hζ t X Z (V i) (fee i)}
    {A : Erdos137.Up.Arrangement hζ V U fee D}
    [Profiles] [Bose] [Degree.SegreTheory]
    (S : Sheet A G) (W : WindowPrice.System E)
    {queries Q : Type} [Fintype queries] [Finite Q]
    (r : queries → Query E (S.B.J × I → Vec E (Erdos137.Up.Calendar.batch G)) S.J)
    {Y : Type} [Finite Y] [Nonempty Y] {A_st : Cone.Env Y}
    (P : Shadow.Stage E A_st)
    (value : P.Y → (S.B.J × I) → Vec E (Erdos137.Up.Calendar.batch G))
    (typed : P.env.Typed S.J value)
    (marker : WindowPrice.Test E P.env) (base : ℝ)
    (t_good : WindowPrice.Test E P.env)
    (ht_eq : marker + Prior.outputs r typed = t_good)
    (s M_good ε_good ε : ℝ)
    (hgood : GoodOpening W P t_good s M_good ε_good)
    (hmarg : S.J.mass * (G : ℝ) ^ 250 * Real.log (Nat.card Q) ≤
      (P.base - base) + M_good - ε_good + ε) :
    let root : Page E (S.B.J × I) (Erdos137.Up.Calendar.batch G) S.J :=
      { Ω := P.Y, fin := P.fin, ne := P.ne, env := P.env
        value := value, typed := typed, marker := marker, base := base }
    S.J.mass * (G : ℝ) ^ 250 * Real.log (Nat.card Q) ≤ root.net W r + ε := by
  intro root
  have hprice : P.base + M_good - ε_good ≤ W.C.cost (root.marker + Prior.outputs r root.typed) := by
    change P.base + M_good - ε_good ≤ W.C.cost (marker + Prior.outputs r typed)
    rw [ht_eq]
    exact hgood.opening.price
  unfold Page.net
  exact (by linarith : S.J.mass * (G : ℝ) ^ 250 * Real.log (Nat.card Q) ≤
    W.C.cost (root.marker + Prior.outputs r root.typed) - root.base + ε)

/-- Concrete deterministic `Env.pi` coordinate-product `root` (`Page`) & `Sheet.Seed.start`
constructor bypassing `Factory.run`, from per-coordinate `Page.net` or `Opening` bounds. -/
theorem sheet_seed_start_of_pi_openings {E : Type} [Field E] [NumberField E]
    {I : Type} [Fintype I] {X Z G M : ℕ} [IsGalois ℚ E] [NeZero M]
    {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, Erdos137.Up.LeafData hζ t X Z (V i) (fee i)}
    {A : Erdos137.Up.Arrangement hζ V U fee D}
    [Profiles] [Bose] [Degree.SegreTheory]
    (S : Sheet A G) (W : WindowPrice.System E)
    {queries Q : Type} [Fintype queries] [Finite Q]
    (r : queries → Query E (S.B.J × I → Vec E (Erdos137.Up.Calendar.batch G)) S.J)
    (p_coord : S.B.J × I → Page E PUnit.{1} (Erdos137.Up.Calendar.batch G) S.J)
    (r_coord : S.B.J × I →
      queries → Query E (PUnit.{1} → Vec E (Erdos137.Up.Calendar.batch G)) S.J)
    (t_coord : ∀ q : S.B.J × I, WindowPrice.Test E (p_coord q).env)
    (ht_coord : ∀ q, t_coord q = (p_coord q).marker + Prior.outputs (r_coord q) (p_coord q).typed)
    (hpi_outputs :
      let root := reindexPage (Equiv.prodPUnit (S.B.J × I)).symm (pagePi p_coord)
      root.marker + Prior.outputs r root.typed = testPi t_coord)
    (a_coord : S.B.J × I → ℝ)
    (hopen : ∀ q, Opening W (t_coord q) (a_coord q))
    (ε : ℝ)
    (hmarg : S.J.mass * (G : ℝ) ^ 250 * Real.log (Nat.card Q) ≤
      ∑ q, (a_coord q - (p_coord q).base) + ε) :
    let root := reindexPage (Equiv.prodPUnit (S.B.J × I)).symm (pagePi p_coord)
    S.J.mass * (G : ℝ) ^ 250 * Real.log (Nat.card Q) ≤ root.net W r + ε := by
  intro root
  let _ := ht_coord
  have hpi : ∑ q, a_coord q ≤ W.C.cost (testPi t_coord) :=
    opening_cost_pi W t_coord a_coord hopen
  have hroot_base : root.base = ∑ q, (p_coord q).base := rfl
  unfold Page.net
  rw [hpi_outputs, hroot_base]
  rw [Finset.sum_sub_distrib] at hmarg
  exact hmarg.trans (add_le_add (sub_le_sub (by convert hpi; rfl) le_rfl) le_rfl)

/-- Concrete `Page E (S.B.J × I) (batch G) S.J` root built deterministically from `Pool.Kit`
coordinate factors via `poolKit_pi_page` (no `Factory.run`). -/
def poolKit_sheet_root {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M : ℕ} [IsGalois ℚ E] [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, Erdos137.Up.LeafData hζ t X Z (V i) (fee i)}
    {A : Erdos137.Up.Arrangement hζ V U fee D}
    (S : Sheet A G)
    {T : Finset (FinPlace E)} {v : FinPlace E} {J₀ : Type} [Fintype J₀]
    {Z₀ d₀ : ℕ} {C₀ ε₀ : ℝ} (r : Pool.Kit T v J₀ Z₀ (Erdos137.Up.Calendar.batch G) d₀ C₀ ε₀)
    (l₀ : Erdos137.Up.Leaves J₀ Z₀) (a₀ b₀ : ℕ) :
    Page E (S.B.J × I) (Erdos137.Up.Calendar.batch G) S.J :=
  poolKit_pi_page (Q' := S.B.J × I) r l₀ a₀ b₀ S.J

theorem poolKit_sheet_root_start {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M : ℕ} [IsGalois ℚ E] [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, Erdos137.Up.LeafData hζ t X Z (V i) (fee i)}
    {A : Erdos137.Up.Arrangement hζ V U fee D}
    [Profiles] [Bose] [Degree.SegreTheory]
    (S : Sheet A G) (W : WindowPrice.System E)
    {T : Finset (FinPlace E)} {v : FinPlace E} {J₀ : Type} [Fintype J₀]
    {Z₀ d₀ : ℕ} {C₀ ε₀ : ℝ} (r : Pool.Kit T v J₀ Z₀ (Erdos137.Up.Calendar.batch G) d₀ C₀ ε₀)
    (l₀ : Erdos137.Up.Leaves J₀ Z₀) {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    {s ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ i : Pool.Places T,
      2 * (G : ℝ) ^ 250 *
        (Pool.Kit.extent l₀ T (Erdos137.Up.Calendar.batch G) d₀ a₀ b₀ i : ℝ) ≤ s) :
    let uQ := Context.ask E (S.B.J × I) (Erdos137.Up.Calendar.batch G) S.J
      (poolKit_uMod T v J₀ Z₀ (Erdos137.Up.Calendar.batch G) d₀ a₀ b₀ l₀) ((G : ℝ) ^ 250)
    let root := poolKit_sheet_root S r l₀ a₀ b₀
    S.J.mass * (G : ℝ) ^ 250 *
        Real.log (Nat.card ((S.B.J × I) →
          r.ctx.Global r.hn (Pool.Kit.extent l₀ T (Erdos137.Up.Calendar.batch G) d₀ a₀ b₀))) ≤
      root.net W uQ + ε := by
  have hnet := poolKit_pi_page_net (Q' := S.B.J × I) W r l₀ ha₀ hb₀ S.J
    (H := (G : ℝ) ^ 250) (by positivity) hs
  exact hnet.trans (le_add_of_nonneg_right hε)

/-- Full concrete `Sheet.Seed` constructor (`UpChebPriceFinish.lean:86-103`) grounded at
`poolKit_sheet_root`, given a `Prior.Route` from `poolKit_sheet_root` to `S.last`. -/
def sheet_seed_of_poolKit {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M : ℕ} [IsGalois ℚ E] [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, Erdos137.Up.LeafData hζ t X Z (V i) (fee i)}
    {A : Erdos137.Up.Arrangement hζ V U fee D}
    [Profiles] [Bose] [Degree.SegreTheory]
    (S : Sheet A G) (W : WindowPrice.System E) (N : ℕ)
    {T : Finset (FinPlace E)} {v : FinPlace E} {J₀ : Type} [Fintype J₀]
    {Z₀ d₀ : ℕ} {C₀ ε₀ : ℝ} (r : Pool.Kit T v J₀ Z₀ (Erdos137.Up.Calendar.batch G) d₀ C₀ ε₀)
    (l₀ : Erdos137.Up.Leaves J₀ Z₀) {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hm_N : ∀ i : Fin (Erdos137.Up.Calendar.batch G),
      N ∣ poolKit_uMod T v J₀ Z₀ (Erdos137.Up.Calendar.batch G) d₀ a₀ b₀ l₀ i)
    {s ε price : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ i : Pool.Places T,
      2 * (G : ℝ) ^ 250 *
        (Pool.Kit.extent l₀ T (Erdos137.Up.Calendar.batch G) d₀ a₀ b₀ i : ℝ) ≤ s)
    (hroute : Prior.Route W
      (Context.ask E (S.B.J × I) (Erdos137.Up.Calendar.batch G) S.J
        (poolKit_uMod T v J₀ Z₀ (Erdos137.Up.Calendar.batch G) d₀ a₀ b₀ l₀) ((G : ℝ) ^ 250))
      (poolKit_sheet_root S r l₀ a₀ b₀) S.last price) :
    S.Seed W N :=
  let ext := Pool.Kit.extent l₀ T (Erdos137.Up.Calendar.batch G) d₀ a₀ b₀
  let uMod := poolKit_uMod T v J₀ Z₀ (Erdos137.Up.Calendar.batch G) d₀ a₀ b₀ l₀
  let hm : r.ctx.Moduli ext uMod :=
    Pool.valid r.closed r.he r.hf r.label_eq (Pool.count l₀ * a₀) (Pool.count l₀ * b₀)
      (poolKit_count_d_le r l₀)
  let hu_ne : ∀ j, uMod j ≠ 0 := fun j => (Pool.width_pos j).ne'
  let first := r.ctx.first r.hn ext hm hm_N (S.B.J × I)
  letI := r.ctx.finite r.hn ext
  { queries := (S.B.J × I) × Fin (Erdos137.Up.Calendar.batch G)
    finR := inferInstance
    Q := (S.B.J × I) → r.ctx.Global r.hn ext
    addQ := inferInstance
    finQ := inferInstance
    r := Context.ask E (S.B.J × I) (Erdos137.Up.Calendar.batch G) S.J uMod ((G : ℝ) ^ 250)
    root := poolKit_sheet_root S r l₀ a₀ b₀
    ε := ε
    price := price
    route := hroute
    code := r.ctx.all r.hn ext (S.B.J × I)
    φ := first.choose
    surj := first.choose_spec.1
    mod_eq := first.choose_spec.2
    coded := r.ctx.coded r.hn ext hm hu_ne
    start := poolKit_sheet_root_start S W r l₀ ha₀ hb₀ hε hs }

/-- Full `Sheet.Seed` constructor from any `root` page carrying a `GoodOpening` / `Opening` bound
and `Prior.Route` to `S.last`. -/
def sheet_seed_of_opening {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M N : ℕ} [IsGalois ℚ E] [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, Erdos137.Up.LeafData hζ t X Z (V i) (fee i)}
    {A : Erdos137.Up.Arrangement hζ V U fee D} [Profiles] [Bose] [Degree.SegreTheory]
    (S : Sheet A G) (W : WindowPrice.System E)
    {queries Q : Type} [Fintype queries] [AddCommGroup Q] [Finite Q]
    (r : queries → Query E (S.B.J × I → Vec E (Erdos137.Up.Calendar.batch G)) S.J)
    (root : Page E (S.B.J × I) (Erdos137.Up.Calendar.batch G) S.J)
    (ε price : ℝ)
    (route : Prior.Route W r root S.last price)
    (code : (S.B.J × I → Vec E (Erdos137.Up.Calendar.batch G)) → Q)
    (φ : Q →+ ((S.B.J × I) × Fin (Erdos137.Up.Calendar.batch G) → ModO E N))
    (surj : Function.Surjective φ)
    (mod_eq : ∀ z i, φ (code z) i = modO N (Prior.flat z i))
    (coded : Coded code r ((G : ℝ) ^ 250))
    (hopen : Opening W (root.marker + Prior.outputs r root.typed)
      (root.base + S.J.mass * (G : ℝ) ^ 250 * Real.log (Nat.card Q) - ε)) :
    S.Seed W N where
  queries := queries
  Q := Q
  r := r
  root := root
  ε := ε
  price := price
  route := route
  code := code
  φ := φ
  surj := surj
  mod_eq := mod_eq
  coded := coded
  start := sheet_seed_start_of_opening S W r root ε hopen

end

end Erdos137.FinalOpen

#print axioms Erdos137.FinalOpen.plain_packet_full_eq_tray
#print axioms Erdos137.FinalOpen.current_blank
#print axioms Erdos137.FinalOpen.snapshot_blank
#print axioms Erdos137.FinalOpen.packetsError_midpoint_of_calibrated
#print axioms Erdos137.FinalOpen.packetsError_pi_midpoint_of_openings
#print axioms Erdos137.FinalOpen.packetsError_pi_midpoint_of_goodOpenings
#print axioms Erdos137.FinalOpen.poolKit_pi_page_net
#print axioms Erdos137.FinalOpen.packetsError_pi_midpoint_of_poolKit
#print axioms Erdos137.FinalOpen.plan_lowerStart_of_calibration
#print axioms Erdos137.FinalOpen.plan_lowerStart_of_carry_full
#print axioms Erdos137.FinalOpen.plan_lowerStart_of_poolKit
#print axioms Erdos137.FinalOpen.sheet_seed_start_of_opening
#print axioms Erdos137.FinalOpen.sheet_seed_start_of_goodOpening
#print axioms Erdos137.FinalOpen.sheet_seed_start_of_pi_openings
#print axioms Erdos137.FinalOpen.poolKit_sheet_root_start
#print axioms Erdos137.FinalOpen.sheet_seed_of_poolKit
#print axioms Erdos137.FinalOpen.sheet_seed_of_opening
