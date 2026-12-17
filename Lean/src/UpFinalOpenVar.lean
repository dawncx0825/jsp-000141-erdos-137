import UpFinalOpenMulti

namespace Erdos137.FinalOpen

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open NumberField Finset Real
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Up Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint Erdos137.Price
open scoped Classical BigOperators
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

noncomputable section
set_option autoImplicit false

/-! ### Part 1: Coordinate-Dependent Context, Moduli, `varGlobal`, `varAsk`, and `multiLeaf_var_page` -/

/-- Coordinate-dependent full root extent at `q : Q'`. -/
abbrev varExt {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {Q' : Type} (a₀ b₀ : Q' → ℕ) (q : Q') : Pool.Places T → ℕ :=
  poolKit_fullExtent r (a₀ q) (b₀ q)

/-- Coordinate-dependent full root modulus vector at `q : Q'`. -/
abbrev varUMod {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {Q' : Type} (a₀ b₀ : Q' → ℕ) (q : Q') : Fin n → ℕ :=
  multiLeaf_uMod r (a₀ q) (b₀ q)

theorem varExt_moduli {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {Q' : Type} (a₀ b₀ : Q' → ℕ) (q : Q') :
    r.ctx.Moduli (varExt r a₀ b₀ q) (varUMod r a₀ b₀ q) :=
  Pool.valid r.closed r.he r.hf r.label_eq
    (Pool.denom J₀ Z * a₀ q) (Pool.denom J₀ Z * b₀ q) r.hd

theorem varUMod_ne_zero {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (_r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {Q' : Type} (a₀ b₀ : Q' → ℕ) (q : Q') (j : Fin n) :
    varUMod _r a₀ b₀ q j ≠ 0 :=
  (Pool.width_pos (K := K) (T := T) (v := v) (n := n)
    (d := Pool.denom J₀ Z * d_kit) (a := Pool.denom J₀ Z * a₀ q)
    (b := Pool.denom J₀ Z * b₀ q) j).ne'

/-- Coordinate-dependent residue query family extending `Context.ask` to `u : Q → Fin n → ℕ`. -/
def varAsk (K : Type) [Field K] (Q : Type) (n : ℕ) (J : Sector)
    (u : Q → Fin n → ℕ) (t : ℝ) (i : Q × Fin n) : Query K (Q → Vec K n) J where
  g := ⟨⟨fun x => x i.1 i.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  cut := .full J
  narrow := le_rfl
  m := u i.1 i.2
  t := t

/-- Coordinate-wise product global residue space `∀ q : Q', r.ctx.Global r.hn (varExt r a₀ b₀ q)`. -/
abbrev varGlobal {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {Q' : Type} (a₀ b₀ : Q' → ℕ) : Type :=
  ∀ q : Q', r.ctx.Global r.hn (varExt r a₀ b₀ q)

theorem varGlobal_finite {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {Q' : Type} [Finite Q'] (a₀ b₀ : Q' → ℕ) :
    Finite (varGlobal r a₀ b₀) := by
  have : ∀ q : Q', Finite (r.ctx.Global r.hn (varExt r a₀ b₀ q)) :=
    fun q => r.ctx.finite r.hn (varExt r a₀ b₀ q)
  infer_instance

/-- Additive coordinate-wise global reduction `(Q' → Vec K n) →+ varGlobal r a₀ b₀`. -/
def varAll {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (Q' : Type) (a₀ b₀ : Q' → ℕ) : (Q' → Vec K n) →+ varGlobal r a₀ b₀ :=
  AddMonoidHom.pi fun q => (r.ctx.reduce r.hn (varExt r a₀ b₀ q)).comp (Pi.evalAddMonoidHom _ q)

theorem varAll_surj {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (Q' : Type) (a₀ b₀ : Q' → ℕ) : Function.Surjective (varAll r Q' a₀ b₀) :=
  fun z => ⟨fun q => (r.ctx.surj r.hn (varExt r a₀ b₀ q) (z q)).choose,
    funext fun q => (r.ctx.surj r.hn (varExt r a₀ b₀ q) (z q)).choose_spec⟩

theorem varCoded {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {Q' : Type} [Fintype Q'] (a₀ b₀ : Q' → ℕ) (J : Sector) (t : ℝ) :
    Coded (varAll r Q' a₀ b₀) (varAsk K Q' n J (varUMod r a₀ b₀) t) t := by
  intro ⟨q, j⟩
  refine ⟨varUMod_ne_zero r a₀ b₀ q j, le_rfl, fun x y hxy => ?_⟩
  exact (r.ctx.coordinates r.hn (varExt r a₀ b₀ q) (varExt_moduli r a₀ b₀ q) (x q) (y q)).mp
    (congrFun hxy q) j

/-- Coordinate-wise product quotient `φ : varGlobal r a₀ b₀ →+ (Q' × Fin n → ModO K m)`
built from per-coordinate `r.ctx.first` whenever `m ∣ varUMod r a₀ b₀ q j` for all `q, j`. -/
theorem varFirst {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {Q' : Type} (a₀ b₀ : Q' → ℕ) {m : ℕ}
    (hm_div : ∀ q (j : Fin n), m ∣ varUMod r a₀ b₀ q j) :
    ∃ φ : varGlobal r a₀ b₀ →+ (Q' × Fin n → ModO K m), Function.Surjective φ ∧
      ∀ z i, φ (varAll r Q' a₀ b₀ z) i = modO m (Prior.flat z i) := by
  have hex : ∀ q : Q',
      ∃ φ_q : (PUnit.{1} → r.ctx.Global r.hn (varExt r a₀ b₀ q)) →+
          (PUnit.{1} × Fin n → ModO K m),
        Function.Surjective φ_q ∧
        ∀ z i, φ_q (r.ctx.all r.hn (varExt r a₀ b₀ q) PUnit.{1} z) i = modO m (Prior.flat z i) :=
    fun q => r.ctx.first r.hn (varExt r a₀ b₀ q) (varExt_moduli r a₀ b₀ q) (hm_div q) PUnit.{1}
  choose φ_q hsurj hmod using hex
  let ψ : ∀ q : Q', r.ctx.Global r.hn (varExt r a₀ b₀ q) →+ (Fin n → ModO K m) := fun q =>
    { toFun := fun g j => φ_q q (fun _ => g) (PUnit.unit, j)
      map_zero' := by
        ext j
        change (φ_q q) 0 (PUnit.unit, j) = 0
        rw [(φ_q q).map_zero]
        rfl
      map_add' := fun g₁ g₂ => by
        ext j
        change (φ_q q) ((fun _ => g₁) + (fun _ => g₂)) (PUnit.unit, j) = _
        rw [(φ_q q).map_add]
        rfl }
  let φ : varGlobal r a₀ b₀ →+ (Q' × Fin n → ModO K m) :=
    { toFun := fun g p => ψ p.1 (g p.1) p.2
      map_zero' := by ext ⟨q, j⟩; exact congrFun ((ψ q).map_zero) j
      map_add' := fun g₁ g₂ => by ext ⟨q, j⟩; exact congrFun ((ψ q).map_add (g₁ q) (g₂ q)) j }
  refine ⟨φ, ?_, ?_⟩
  · intro y
    have hpre : ∀ q : Q', ∃ g_q : r.ctx.Global r.hn (varExt r a₀ b₀ q),
        ∀ j, ψ q g_q j = y (q, j) := by
      intro q
      obtain ⟨g_q, hg_q⟩ := hsurj q (fun p => y (q, p.2))
      refine ⟨g_q PUnit.unit, fun j => ?_⟩
      change φ_q q (fun _ => g_q PUnit.unit) (PUnit.unit, j) = y (q, j)
      have hconst : (fun _ : PUnit.{1} => g_q PUnit.unit) = g_q := by ext ⟨⟩; rfl
      rw [hconst, hg_q]
    choose g hg using hpre
    refine ⟨g, funext fun ⟨q, j⟩ => hg q j⟩
  · intro z ⟨q, j⟩
    change φ_q q (fun _ => r.ctx.reduce r.hn (varExt r a₀ b₀ q) (z q)) (PUnit.unit, j) =
      modO m (z q j)
    have hall : (fun _ : PUnit.{1} => r.ctx.reduce r.hn (varExt r a₀ b₀ q) (z q)) =
        r.ctx.all r.hn (varExt r a₀ b₀ q) PUnit.{1} (fun _ => z q) := rfl
    rw [hall, hmod q (fun _ => z q) (PUnit.unit, j)]
    rfl

/-- Exact entropy formula `Real.log (Nat.card (varGlobal r a₀ b₀)) = ∑ q, r.ctx.logSize (varExt r a₀ b₀ q)`. -/
theorem multiLeaf_var_logSize {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {Q' : Type} [Fintype Q'] (a₀ b₀ : Q' → ℕ) :
    Real.log (Nat.card (varGlobal r a₀ b₀)) =
      ∑ q : Q', r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q)) := by
  have _ : Finite (varGlobal r a₀ b₀) := varGlobal_finite r a₀ b₀
  have hpos : ∀ q : Q', (Nat.card (r.ctx.Global r.hn (varExt r a₀ b₀ q)) : ℝ) ≠ 0 :=
    fun q => (Nat.cast_pos.mpr (r.ctx.positive r.hn (varExt r a₀ b₀ q))).ne'
  rw [varGlobal, Nat.card_pi, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hcard1 := r.ctx.card_all r.hn (varExt r a₀ b₀ q) PUnit.{1}
    rw [Fintype.card_unique, Nat.cast_one, one_mul] at hcard1
    have hu : Nat.card (PUnit.{1} → r.ctx.Global r.hn (varExt r a₀ b₀ q)) =
        Nat.card (r.ctx.Global r.hn (varExt r a₀ b₀ q)) :=
      Nat.card_congr (Equiv.funUnique PUnit.{1} _)
    rw [← hu]
    exact hcard1
  · exact fun q _ => hpos q

/-- Sum of leaf logSizes equals `poolKit_fullExtent` logSize. -/
theorem multiLeaf_sum_leaf_logSize {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) :
    (∑ l : Leaves J₀ Z, r.ctx.logSize (Pool.Kit.extent l T n d_kit a₀ b₀)) =
      r.ctx.logSize (poolKit_fullExtent r a₀ b₀) := by
  unfold Context.logSize
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have hds := Pool.depth_sum (K := K) (T := T) (n := n) (d := d_kit) (a := a₀) (b := b₀)
    (Pool.count : Leaves J₀ Z → ℕ) (Pool.sum_count J₀ Z) i
  simpa only [← Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hds

/-- Exact relation between `Pool.amount` and `r.ctx.logSize (poolKit_fullExtent r a₀ b₀)`. -/
theorem multiLeaf_amount_eq_logSize {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) :
    r.ctx.logSize (poolKit_fullExtent r a₀ b₀) =
      (Module.finrank ℚ K : ℝ) * ((n : ℝ) *
        Pool.amount v T n (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀)) := by
  rw [← multiLeaf_sum_leaf_logSize r a₀ b₀]
  have hterm : ∀ l : Leaves J₀ Z,
      r.ctx.logSize (Pool.Kit.extent l T n d_kit a₀ b₀) =
        portion l * ((Module.finrank ℚ K : ℝ) * ((n : ℝ) *
          Pool.amount v T n (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀))) := by
    intro l
    rw [(r.valid_signal l a₀ b₀).2]
    ring
  simp_rw [hterm, ← Finset.sum_mul, Erdos137.Up.portions J₀ Z, one_mul]

/-- Coordinate-dependent deterministic `Env.pi` product page built from `multiLeaf_startPage`. -/
def multiLeaf_var_page {K Q' S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Fintype Q']
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e : ℝ} {H_f : Q' → ℝ} {f : Q' → Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁]
    (F₀ : ∀ q : Q', Factory K S₁ PUnit.{1} n e (fun _ => H_f q) portion (fun l _ => f q l) 0 univ J)
    (a₀ b₀ : Q' → ℕ) : Prior.Page K Q' n J :=
  reindexPage (Equiv.prodPUnit Q').symm
    (pagePi fun q : Q' => multiLeaf_startPage r (F₀ q) (a₀ q) (b₀ q))

theorem multiLeaf_var_page_value {K Q' S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Fintype Q']
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e : ℝ} {H_f : Q' → ℝ} {f : Q' → Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁]
    (F₀ : ∀ q : Q', Factory K S₁ PUnit.{1} n e (fun _ => H_f q) portion (fun l _ => f q l) 0 univ J)
    (a₀ b₀ : Q' → ℕ)
    (z : (multiLeaf_var_page r F₀ a₀ b₀).Ω) (q : Q') (i : Fin n) :
    (multiLeaf_var_page r F₀ a₀ b₀).value z q i =
      (multiLeafFleet r (F₀ q) (a₀ q) (b₀ q)).out PUnit.unit (z q) i :=
  rfl

/-! ### Part 2: Generalized `multiLeaf_var_net`, `multiLeaf_var_lowerStart`, `multiLeaf_var_sheet_start` -/

private theorem multiLeaf_var_page_outputs_eq {K Q' S₁ : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [Fintype Q']
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e : ℝ} {H_f : Q' → ℝ} {f : Q' → Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁]
    (F₀ : ∀ q : Q', Factory K S₁ PUnit.{1} n e (fun _ => H_f q) portion (fun l _ => f q l) 0 univ J)
    (a₀ b₀ : Q' → ℕ) (uMod : Q' → Fin n → ℕ) (H : ℝ) :
    Prior.outputs (varAsk K Q' n J uMod H)
        (multiLeaf_var_page r F₀ a₀ b₀).typed =
      testPi (fun q : Q' =>
        Prior.outputs (Context.ask K PUnit.{1} n J (uMod q) H)
          (multiLeaf_startPage r (F₀ q) (a₀ q) (b₀ q)).typed) := by
  have _ : ∀ q : Q', Finite (MultiLeafInput r (a₀ q) (b₀ q)) :=
    fun q => multiLeafInput_finite r (a₀ q) (b₀ q)
  have _ : ∀ q : Q', Nonempty (MultiLeafInput r (a₀ q) (b₀ q)) :=
    fun q => multiLeafInput_nonempty r (a₀ q) (b₀ q)
  unfold Prior.outputs testPi
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_sum, Fintype.sum_prod_type, @Finset.univ_unique PUnit.{1}, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = (WindowPrice.Test.pull (localPi (fun q' : Q' => (multiLeaf_startPage r (F₀ q') (a₀ q') (b₀ q')).env) q))
    (WindowPrice.Test.tap _ H)
  have hpull : ∀ {X Y : Type} {A : Cone.Env X} {E : Cone.Env Y} {g' : Y → X} (hg' : E.Local A g')
      (tp : Tap K A) (t : ℝ),
      (WindowPrice.Test.pull hg') (WindowPrice.Test.tap tp t) = WindowPrice.Test.tap (tp.pull hg') t :=
    fun _ _ _ => rfl
  rw [hpull]
  exact congrArg (fun z => WindowPrice.Test.run (.tap z) H) (Tap.ext rfl rfl rfl)

private theorem testPi_add_var {K ι : Type} [Field K] [Fintype ι] {X : ι → Type}
    {A : ∀ i, Cone.Env (X i)} (t₁ t₂ : ∀ i, WindowPrice.Test K (A i)) :
    testPi t₁ + testPi t₂ = testPi (fun i => t₁ i + t₂ i) := by
  unfold testPi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (WindowPrice.Test.pull (localPi A i)).map_add (t₁ i) (t₂ i) |>.symm

/-- Coordinate-dependent `Env.pi` product net lower bound on `multiLeaf_var_page`. -/
theorem multiLeaf_var_net {K Q' S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory] [Fintype Q']
    (B₀ : WindowPrice.System K)
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e : ℝ} {H_f : Q' → ℝ} {f : Q' → Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁]
    (F₀ : ∀ q : Q', Factory K S₁ PUnit.{1} n e (fun _ => H_f q) portion (fun l _ => f q l) 0 univ J)
    (hf_mass : ∀ q l, (f q l).mass = J.mass)
    {a₀ b₀ : Q' → ℕ} (ha₀ : ∀ q, 0 < a₀ q) (hb₀ : ∀ q, 0 < b₀ q)
    {H : ℝ} {s_open ε_aux : Q' → ℝ}
    (hs_nn : ∀ q, 0 ≤ s_open q) (hH : 0 ≤ H) (he0 : 0 ≤ e) (hε_aux : ∀ q, 0 < ε_aux q)
    (hs : ∀ q (i : Pool.Places T),
      2 * (H + (circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2)) *
        (poolKit_fullExtent r (a₀ q) (b₀ q) i : ℝ) ≤ s_open q)
    (hHf : ∀ q, s_open q + H +
      (circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2) + s_open q / 2 ≤ H_f q) :
    let p_pi := multiLeaf_var_page r F₀ a₀ b₀
    let uQ := varAsk K Q' n J (varUMod r a₀ b₀) H
    let δ : Q' → ℝ := fun q =>
      4 * (∑ i : Pool.Places T, cirFallSum r (a₀ q) (b₀ q) i H ((F₀ q).D PUnit.unit)) +
      3 * (J.mass * ((circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2)) *
        r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q))) +
      6 * (multiLeafFleet r (F₀ q) (a₀ q) (b₀ q)).work.err + ε_aux q
    J.mass * H * Real.log (Nat.card (varGlobal r a₀ b₀)) - (∑ q : Q', δ q) ≤
      p_pi.net B₀ uQ := by
  intro p_pi uQ δ
  have _ : ∀ q, Finite (MultiLeafInput r (a₀ q) (b₀ q)) :=
    fun q => multiLeafInput_finite r (a₀ q) (b₀ q)
  have _ : ∀ q, Nonempty (MultiLeafInput r (a₀ q) (b₀ q)) :=
    fun q => multiLeafInput_nonempty r (a₀ q) (b₀ q)
  let p_coord : Q' → Prior.Page K PUnit.{1} n J :=
    fun q => multiLeaf_startPage r (F₀ q) (a₀ q) (b₀ q)
  let uQ_coord : ∀ q : Q', _ :=
    fun q => Context.ask K PUnit.{1} n J (varUMod r a₀ b₀ q) H
  let M_c : Q' → ℝ := fun q =>
    J.mass * H * r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q))
  have hOpen_coord : ∀ q : Q',
      Opening B₀ ((p_coord q).marker + Prior.outputs (uQ_coord q) (p_coord q).typed)
        ((p_coord q).base + M_c q - δ q) := fun q =>
    initial_opening (multiLeafFleet r (F₀ q) (a₀ q) (b₀ q)) (uQ_coord q)
      (multiLeaf_goodOpening B₀ r (F₀ q) (hf_mass q) (ha₀ q) (hb₀ q)
        (hs_nn q) hH he0 (hε_aux q) (hs q) (hHf q))
  have hCost_pi := opening_cost_pi B₀
    (fun q : Q' => (p_coord q).marker + Prior.outputs (uQ_coord q) (p_coord q).typed) _ hOpen_coord
  have harg : p_pi.marker + Prior.outputs uQ p_pi.typed =
      testPi (fun q : Q' => (p_coord q).marker + Prior.outputs (uQ_coord q) (p_coord q).typed) := by
    have ho :
        (Prior.outputs uQ p_pi.typed : WindowPrice.Test K (Env.pi fun q : Q' => (p_coord q).env)) =
          testPi (fun q : Q' => Prior.outputs (uQ_coord q) (p_coord q).typed) :=
      multiLeaf_var_page_outputs_eq r F₀ a₀ b₀ (varUMod r a₀ b₀) H
    show (testPi (fun q : Q' => (p_coord q).marker) :
          WindowPrice.Test K (Env.pi fun q : Q' => (p_coord q).env)) +
        (Prior.outputs uQ p_pi.typed : WindowPrice.Test K (Env.pi fun q : Q' => (p_coord q).env)) = _
    rw [ho]
    exact testPi_add_var _ _
  have hcost_eq :
      B₀.C.cost (p_pi.marker + Prior.outputs uQ p_pi.typed) =
        B₀.C.cost (testPi (fun q : Q' => (p_coord q).marker + Prior.outputs (uQ_coord q) (p_coord q).typed)) := by
    rw [harg]
    rfl
  rw [← hcost_eq] at hCost_pi
  have hp_base : p_pi.base = ∑ q : Q', (p_coord q).base := rfl
  unfold Page.net
  rw [multiLeaf_var_logSize r a₀ b₀]
  have hsum_eq : (∑ q : Q', ((p_coord q).base + M_c q - δ q)) =
      p_pi.base + (∑ q : Q', M_c q) - ∑ q : Q', δ q := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp_base]
  rw [hsum_eq] at hCost_pi
  have hMc : (∑ q : Q', M_c q) = J.mass * H * ∑ q : Q', r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q)) := by
    simp only [M_c, Finset.mul_sum]
  rw [hMc] at hCost_pi
  linarith

/-- Coordinate-dependent deterministic `Env.pi` packet midpoint lower bound (`LowerStart`-compatible). -/
theorem multiLeaf_var_lowerStart {K Λ S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z G n b d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z b d_kit C_kit ε_kit)
    {e : ℝ} {H_f : (Fin G → Fin n) → ℝ} {f : (Fin G → Fin n) → Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁]
    (F₀ : ∀ q : Fin G → Fin n,
      Factory K S₁ PUnit.{1} b e (fun _ => H_f q) portion (fun l _ => f q l) 0 univ J)
    (hf_mass : ∀ q l, (f q l).mass = J.mass)
    {a₀ b₀ : (Fin G → Fin n) → ℕ} (ha₀ : ∀ q, 0 < a₀ q) (hb₀ : ∀ q, 0 < b₀ q)
    (W : WindowPrice.System K)
    {α β σ : Type} (C : Menu K α β σ G n) (k : Λ → ℕ) (top base0 ζ : ℝ)
    (s_open ε_aux : (Fin G → Fin n) → ℝ)
    [NeZero b] [NeZero n] (hJ : 0 < J.mass) (hs_nn : ∀ q, 0 ≤ s_open q) (htop : 0 ≤ top)
    (he0 : 0 ≤ e) (hε_aux : ∀ q, 0 < ε_aux q)
    (hs : ∀ q (i : Pool.Places T),
      2 * (top + (circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2)) *
        (poolKit_fullExtent r (a₀ q) (b₀ q) i : ℝ) ≤ s_open q)
    (hHf : ∀ q, s_open q + top +
      (circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2) + s_open q / 2 ≤ H_f q)
    (l : Λ) [NeZero (k l)]
    (hm_div : ∀ q (j : Fin b), k l ∣ varUMod r a₀ b₀ q j)
    (hmarg :
      let δ : (Fin G → Fin n) → ℝ := fun q =>
        4 * (∑ i : Pool.Places T, cirFallSum r (a₀ q) (b₀ q) i top ((F₀ q).D PUnit.unit)) +
        3 * (J.mass * ((circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2)) *
          r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q))) +
        6 * (multiLeafFleet r (F₀ q) (a₀ q) (b₀ q)).work.err + ε_aux q
      Joint.scale G n b J.mass * (base0 + (top / 2) * C.slope 1 - ζ) + (∑ q, δ q) ≤
        J.mass * (top / 2) *
          (∑ q : Fin G → Fin n, r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q)))) :
    -ζ ≤ Packets.error W
      (packet (fun _ => Cut.full J) (fun _ => le_rfl)
        (multiLeaf_var_page r F₀ a₀ b₀) k top J.mass
        (fun m => base0 + top * Packets.prefixRate K (k m)))
      l (C.slope (k l)) (top / 2) := by
  let p₀ := multiLeaf_var_page r F₀ a₀ b₀
  let uMod := varUMod r a₀ b₀
  let uQ := varAsk K (Fin G → Fin n) b J uMod top
  have : Finite (varGlobal r a₀ b₀) := varGlobal_finite r a₀ b₀
  obtain ⟨φ, hφ, hφ_eq⟩ := varFirst r a₀ b₀ hm_div
  let unflat : ((Fin G → Fin n) × Fin b → 𝓞 K) → ((Fin G → Fin n) → Shadow.Vec K b) :=
    fun z q j => z (q, j)
  let f_flat : ((Fin G → Fin n) × Fin b → 𝓞 K) → varGlobal r a₀ b₀ :=
    fun z => varAll r (Fin G → Fin n) a₀ b₀ (unflat z)
  have hφ_flat : ∀ z i, φ (f_flat z) i = modO (k l) (z i) := fun z i => hφ_eq (unflat z) i
  have hf_eq : f_flat ∘ (Prior.flat ∘ p₀.value) =
      varAll r (Fin G → Fin n) a₀ b₀ ∘ p₀.value := rfl
  have hnet := multiLeaf_var_net W r F₀ hf_mass ha₀ hb₀ hs_nn htop he0 hε_aux hs hHf
  let δ : (Fin G → Fin n) → ℝ := fun q =>
    4 * (∑ i : Pool.Places T, cirFallSum r (a₀ q) (b₀ q) i top ((F₀ q).D PUnit.unit)) +
    3 * (J.mass * ((circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2)) *
      r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q))) +
    6 * (multiLeafFleet r (F₀ q) (a₀ q) (b₀ q)).work.err + ε_aux q
  have hS_cost :
      (p₀.base - ∑ q, δ q) +
        J.mass * top * Real.log (Nat.card (varGlobal r a₀ b₀)) ≤
      W.C.cost (p₀.marker + Prior.outputs uQ p₀.typed) := by
    dsimp only [uQ, p₀, uMod, δ] at hnet ⊢
    unfold Page.net at hnet
    linarith
  have hread : ∀ L : ScaledModel W.v₀ 0,
      (p₀.marker + Prior.outputs uQ p₀.typed).read L ≤
        p₀.marker.read L ⊔
          Read.tap (Cone.up top) (fun _ => f_flat ∘ (Prior.flat ∘ p₀.value)) := by
    intro L
    rw [Test.read_add, hf_eq]
    exact sup_le_sup_left
      (coded_le p₀.typed (varAll r (Fin G → Fin n) a₀ b₀) uQ (varCoded r a₀ b₀ J top))
      (p₀.marker.read L)
  refine packetsError_midpoint_of_calibrated W (fun _ => Cut.full J) (fun _ => le_rfl)
    (fun _ => rfl) p₀ C k top J.mass base0 ζ hJ htop rfl l f_flat φ hφ hφ_flat
    (p₀.marker + Prior.outputs uQ p₀.typed) hread hS_cost ?_
  rw [multiLeaf_var_logSize r a₀ b₀]
  dsimp only [δ] at hmarg ⊢
  linarith

/-- Coordinate-dependent `Sheet.Seed.start` lower bound (`UpChebPriceFinish.lean:102`). -/
theorem multiLeaf_var_sheet_start {E S₁ : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M : ℕ} [IsGalois ℚ E] [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, Erdos137.Up.LeafData hζ t X Z (V i) (fee i)}
    {A : Erdos137.Up.Arrangement hζ V U fee D}
    [Profiles] [Bose] [Degree.SegreTheory]
    (S : Sheet A G) (W : WindowPrice.System E)
    {T : Finset (FinPlace E)} {v : FinPlace E} {J₀ : Type} [Fintype J₀]
    {Z₀ d₀ : ℕ} {C₀ ε₀ : ℝ} (r : Pool.Kit T v J₀ Z₀ (Erdos137.Up.Calendar.batch G) d₀ C₀ ε₀)
    {e : ℝ} {H_f : (S.B.J × I) → ℝ} {f : (S.B.J × I) → Leaves J₀ Z₀ → Sector}
    [Fintype S₁]
    (F₀ : ∀ q : S.B.J × I,
      Factory E S₁ PUnit.{1} (Erdos137.Up.Calendar.batch G) e (fun _ => H_f q)
        portion (fun l _ => f q l) 0 univ S.J)
    (hf_mass : ∀ q l, (f q l).mass = S.J.mass)
    {a₀ b₀ : (S.B.J × I) → ℕ} (ha₀ : ∀ q, 0 < a₀ q) (hb₀ : ∀ q, 0 < b₀ q)
    {ε : ℝ} {s_open ε_aux : (S.B.J × I) → ℝ}
    (hs_nn : ∀ q, 0 ≤ s_open q) (he0 : 0 ≤ e) (hε_aux : ∀ q, 0 < ε_aux q)
    (hs : ∀ q (i : Pool.Places T),
      2 * ((G : ℝ) ^ 250 + (circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2)) *
        (poolKit_fullExtent r (a₀ q) (b₀ q) i : ℝ) ≤ s_open q)
    (hHf : ∀ q, s_open q + (G : ℝ) ^ 250 +
      (circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2) + s_open q / 2 ≤ H_f q)
    (hε :
      ∑ q : S.B.J × I,
        (4 * (∑ i : Pool.Places T, cirFallSum r (a₀ q) (b₀ q) i ((G : ℝ) ^ 250) ((F₀ q).D PUnit.unit)) +
        3 * (S.J.mass * ((circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2)) *
          r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q))) +
        6 * (multiLeafFleet r (F₀ q) (a₀ q) (b₀ q)).work.err + ε_aux q) ≤ ε) :
    let uQ := varAsk E (S.B.J × I) (Erdos137.Up.Calendar.batch G) S.J
      (varUMod r a₀ b₀) ((G : ℝ) ^ 250)
    let root := multiLeaf_var_page r F₀ a₀ b₀
    S.J.mass * (G : ℝ) ^ 250 * Real.log (Nat.card (varGlobal r a₀ b₀)) ≤
      root.net W uQ + ε := by
  intro uQ root
  dsimp only [uQ, root]
  have hnet := multiLeaf_var_net W r F₀ hf_mass ha₀ hb₀ hs_nn (by positivity) he0 hε_aux hs hHf
  dsimp only at hnet
  linarith

/-- Package `multiLeaf_var_page` directly into a concrete `Sheet.Seed W N` once `Route`
and coordinate divisibility `N ∣ varUMod r a₀ b₀ q j` are supplied. -/
def multiLeaf_var_sheet_seed {E S₁ : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M : ℕ} [IsGalois ℚ E] [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, Erdos137.Up.LeafData hζ t X Z (V i) (fee i)}
    {A : Erdos137.Up.Arrangement hζ V U fee D}
    [Profiles] [Bose] [Degree.SegreTheory]
    (S : Sheet A G) (W : WindowPrice.System E) (N : ℕ)
    {T : Finset (FinPlace E)} {v : FinPlace E} {J₀ : Type} [Fintype J₀]
    {Z₀ d₀ : ℕ} {C₀ ε₀ : ℝ} (r : Pool.Kit T v J₀ Z₀ (Erdos137.Up.Calendar.batch G) d₀ C₀ ε₀)
    {e : ℝ} {H_f : (S.B.J × I) → ℝ} {f : (S.B.J × I) → Leaves J₀ Z₀ → Sector}
    [Fintype S₁]
    (F₀ : ∀ q : S.B.J × I,
      Factory E S₁ PUnit.{1} (Erdos137.Up.Calendar.batch G) e (fun _ => H_f q)
        portion (fun l _ => f q l) 0 univ S.J)
    (hf_mass : ∀ q l, (f q l).mass = S.J.mass)
    {a₀ b₀ : (S.B.J × I) → ℕ} (ha₀ : ∀ q, 0 < a₀ q) (hb₀ : ∀ q, 0 < b₀ q)
    {ε price : ℝ} {s_open ε_aux : (S.B.J × I) → ℝ}
    (hs_nn : ∀ q, 0 ≤ s_open q) (he0 : 0 ≤ e) (hε_aux : ∀ q, 0 < ε_aux q)
    (hs : ∀ q (i : Pool.Places T),
      2 * ((G : ℝ) ^ 250 + (circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2)) *
        (poolKit_fullExtent r (a₀ q) (b₀ q) i : ℝ) ≤ s_open q)
    (hHf : ∀ q, s_open q + (G : ℝ) ^ 250 +
      (circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2) + s_open q / 2 ≤ H_f q)
    (hε :
      ∑ q : S.B.J × I,
        (4 * (∑ i : Pool.Places T, cirFallSum r (a₀ q) (b₀ q) i ((G : ℝ) ^ 250) ((F₀ q).D PUnit.unit)) +
        3 * (S.J.mass * ((circuitMaxDepth ((F₀ q).D PUnit.unit) : ℝ) * e * (s_open q / 2)) *
          r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q))) +
        6 * (multiLeafFleet r (F₀ q) (a₀ q) (b₀ q)).work.err + ε_aux q) ≤ ε)
    (hm_div : ∀ q (j : Fin (Erdos137.Up.Calendar.batch G)), N ∣ varUMod r a₀ b₀ q j)
    (hroute : Prior.Route W
      (varAsk E (S.B.J × I) (Erdos137.Up.Calendar.batch G) S.J (varUMod r a₀ b₀) ((G : ℝ) ^ 250))
      (multiLeaf_var_page r F₀ a₀ b₀) S.last price) :
    S.Seed W N :=
  let hfin := varGlobal_finite r a₀ b₀
  let hfirst := varFirst r a₀ b₀ hm_div
  { queries := (S.B.J × I) × Fin (Erdos137.Up.Calendar.batch G)
    finR := inferInstance
    Q := varGlobal r a₀ b₀
    addQ := inferInstance
    finQ := hfin
    r := varAsk E (S.B.J × I) (Erdos137.Up.Calendar.batch G) S.J (varUMod r a₀ b₀) ((G : ℝ) ^ 250)
    root := multiLeaf_var_page r F₀ a₀ b₀
    ε := ε
    price := price
    route := hroute
    code := varAll r (S.B.J × I) a₀ b₀
    φ := hfirst.choose
    surj := hfirst.choose_spec.1
    mod_eq := hfirst.choose_spec.2
    coded := varCoded r a₀ b₀ S.J ((G : ℝ) ^ 250)
    start := multiLeaf_var_sheet_start S W r F₀ hf_mass ha₀ hb₀ hs_nn he0 hε_aux hs hHf hε }

/-! ### Part 3: Per-Coordinate Signal Archimedean, Power/RMS, and Entropy UB Helpers -/

theorem exists_basis_arch_const {K S₁ : Type} [Field K] [NumberField K] [Fintype S₁]
    (b : Module.Basis S₁ ℤ (𝓞 K)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : 𝓞 K) (W : ℝ),
      (∀ σ : K →+* ℂ, ‖σ x‖ ≤ W) → ∀ i : S₁, |(b.equivFun x i : ℝ)| ≤ C * W := by
  obtain ⟨C₀, hC₀, hcoord⟩ := Carry.coordinate_bound K
  let b₀ := RingOfIntegers.basis K
  let M : ℝ := ∑ j, ∑ s : S₁, |(b.equivFun (b₀ j) s : ℝ)|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max 1 (M * C₀), le_max_left .., fun x W hx i => ?_⟩
  have hW : 0 ≤ W := (norm_nonneg _).trans (hx Classical.ofNonempty)
  have hrec : x = ∑ j, (b₀.equivFun x j : ℤ) • b₀ j := Shadow.reconstruct b₀ x
  have hsum : (b.equivFun x i : ℝ) =
      ∑ j, (b₀.equivFun x j : ℝ) * (b.equivFun (b₀ j) i : ℝ) := by
    conv_lhs => rw [hrec]
    simp only [map_sum, Finset.sum_apply, map_zsmul,
      Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |(b₀.equivFun x j : ℝ) * (b.equivFun (b₀ j) i : ℝ)|
      = ∑ j, |(b₀.equivFun x j : ℝ)| * |(b.equivFun (b₀ j) i : ℝ)| := by
          simp_rw [abs_mul]
    _ ≤ ∑ j, (C₀ * W) * |(b.equivFun (b₀ j) i : ℝ)| :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hcoord x W hx j) (abs_nonneg _)
    _ = (∑ j, |(b.equivFun (b₀ j) i : ℝ)|) * (C₀ * W) := by
          rw [← Finset.mul_sum]; ring
    _ ≤ M * (C₀ * W) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (zero_le_one.trans hC₀) hW)
          exact Finset.sum_le_sum fun j _ =>
            Finset.single_le_sum (f := fun s : S₁ => |(b.equivFun (b₀ j) s : ℝ)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    _ ≤ max 1 (M * C₀) * W := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right ..) hW

private theorem within_norm_le_var {K S₁ : Type} [Field K] [NumberField K] [Fintype S₁]
    (b : Module.Basis S₁ ℤ (𝓞 K)) {w : ℝ} {x : 𝓞 K} (hx : Within b w x) (τ : K →+* ℂ) :
    ‖τ (x : K)‖ ≤ (∑ i : S₁, ‖τ ((b i : 𝓞 K) : K)‖) * Real.exp w := by
  have hsum : x = ∑ i : S₁, (b.equivFun x i : ℤ) • b i := Shadow.reconstruct b x
  have hxK : (x : K) = ∑ i : S₁, ((b.equivFun x i : ℤ) : K) * ((b i : 𝓞 K) : K) := by
    conv_lhs => rw [hsum]
    simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast]
  rw [hxK, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)

private theorem circuitWidth_add_eq {K P S₁ : Type} [Field K] [NumberField K] [Fintype S₁]
    {n : ℕ} {e : ℝ} {weight : P → ℝ}
    (b : Module.Basis S₁ ℤ (𝓞 K)) (ℓ : ℝ) (Y₁ Y₂ : P → ℝ) :
    ∀ {d : ℕ} {T_s : Finset P} {I : P → Fin n → Sector} {J : Sector}
      (C : Circuit K P n e weight I d T_s J),
      C.width b (fun l => Y₁ l + Y₂ l) ℓ = C.width b Y₁ ℓ + ∑ l ∈ T_s, Y₂ l
  | _, _, _, _, .leaf l _ _ M => by
      simp only [Circuit.width, Finset.sum_singleton]
      ring
  | _, _, _, _, .gate _ _ hd left right B => by
      have ihL := circuitWidth_add_eq b ℓ Y₁ Y₂ left
      have ihR := circuitWidth_add_eq b ℓ Y₁ Y₂ right
      simp only [Circuit.width] at ihL ihR ⊢
      rw [ihL, ihR, Finset.sum_union hd]
      ring

private theorem amount_nonneg {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (T : Finset (FinPlace K)) (n d a b : ℕ) :
    0 ≤ Pool.amount v T n d a b := by
  unfold Pool.amount Shear.unitWidth
  have hmod : (1 : ℝ) ≤ Pool.modulus v T a b := by exact_mod_cast Pool.modulus_pos v T a b
  have hlogm : 0 ≤ Real.log (Pool.modulus v T a b) := Real.log_nonneg hmod
  have hvp : (1 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
  have hlogp : 0 ≤ Real.log (v.resPrime.val : ℝ) := Real.log_nonneg hvp
  positivity

/-- Width offset (independent of `(a₀, b₀)`) used in `multiLeaf_var_signal_arch`. -/
def multiLeaf_archWidth {K S₁ : Type} [Field K] [NumberField K] [Fintype S₁]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J) : ℝ :=
  let C_b := (exists_basis_arch_const F₀.b).choose
  let W₀ := Real.log (C_b * max 1 C_kit)
  ((multiLeafFactory r F₀).D PUnit.unit).width F₀.b (fun _ => W₀) F₀.ℓ

/-- Direct leaf signal archimedean bound from `Pool.Kit.signal_arch` at `(a₀ q, b₀ q)`. -/
theorem multiLeaf_var_leaf_arch {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {Q' : Type} (a₀ b₀ : Q' → ℕ) (q : Q') (l : Leaves J₀ Z)
    (sym : MultiLeafInput r (a₀ q) (b₀ q)) (i : Fin n) (τ : K →+* ℂ) :
    ‖τ (r.signal l (a₀ q) (b₀ q) (sym l) i)‖ ≤
      C_kit * Real.exp (portion l *
        Pool.amount v T n (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀ q)
          (Pool.denom J₀ Z * b₀ q)) :=
  r.signal_arch l (a₀ q) (b₀ q) (sym l) i τ

private theorem eqRec_fleet_within {K X P Q S₁ : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] {n₀ : ℕ} {A : Env X} {x : Q → P → X → Vec K n₀}
    {e : ℝ} {H : Q → ℝ} {weight : P → ℝ} {I : P → Fin n₀ → Sector}
    {d : ℕ} {T_s : Finset P} {J : Sector} {s₁ s₂ : Finset Q} (hs : s₁ = s₂)
    (G : Fleet A x e H weight I d T_s J s₁)
    [Fintype S₁] (b : Module.Basis S₁ ℤ (𝓞 K)) (w : ℝ) (q : Q)
    (hG : ∀ y i, Within b w (G.out q y i)) :
    ∀ y i, Within b w ((hs ▸ G).out q y i) := by
  subst hs
  exact hG

private theorem multiLeafFleet_within {K S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁]
    (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (a₀ b₀ : ℕ) :
    ∀ (y : (multiLeafFleet r F₀ a₀ b₀).work.Y) (i : Fin n),
    Within F₀.b
      (multiLeaf_archWidth r F₀ +
        Pool.amount v T n (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀))
      ((multiLeafFleet r F₀ a₀ b₀).out PUnit.unit y i) := by
  have _ := multiLeafInput_finite r a₀ b₀
  have _ := multiLeafInput_nonempty r a₀ b₀
  let F_q := multiLeafFactory r F₀
  let C_b := (exists_basis_arch_const F₀.b).choose
  have hCb_ge : 1 ≤ C_b := (exists_basis_arch_const F₀.b).choose_spec.1
  have hCb_bound := (exists_basis_arch_const F₀.b).choose_spec.2
  let W₀ : ℝ := Real.log (C_b * max 1 C_kit)
  have hCW_ge : 1 ≤ C_b * max 1 C_kit := one_le_mul_of_one_le_of_one_le hCb_ge (le_max_left ..)
  have hW₀_nn : 0 ≤ W₀ := Real.log_nonneg hCW_ge
  let A_q : ℝ :=
    Pool.amount v T n (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀)
  have hAq_nn : 0 ≤ A_q := amount_nonneg v T n _ _ _
  let Y_q : Leaves J₀ Z → ℝ := fun l => W₀ + portion l * A_q
  have hYq_nn : ∀ l : Leaves J₀ Z, 0 ≤ Y_q l := fun l =>
    add_nonneg hW₀_nn (mul_nonneg (by cases l <;> simp [portion] <;> positivity) hAq_nn)
  let F_empty := Fleet.empty (multiLeafEnv r f a₀ b₀) (multiLeafRaw r a₀ b₀)
    e (fun _ => H_f) portion (fun l _ => f l) 0 univ J
  have hy : ∀ l (u : F_empty.work.Y) (j : Fin n),
      Within F₀.b (Y_q l) (multiLeafRaw r a₀ b₀ PUnit.unit l (F_empty.work.proj u) j) := by
    intro l u j s
    have harch : ∀ σ : K →+* ℂ,
        ‖σ (multiLeafRaw r a₀ b₀ PUnit.unit l (F_empty.work.proj u) j)‖ ≤
          C_kit * Real.exp (portion l * A_q) :=
      fun σ => r.signal_arch l a₀ b₀ (F_empty.work.proj u l) j σ
    refine (hCb_bound _ _ harch s).trans ?_
    calc C_b * (C_kit * Real.exp (portion l * A_q))
        ≤ C_b * (max 1 C_kit * Real.exp (portion l * A_q)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
            (zero_le_one.trans hCb_ge)
      _ = (C_b * max 1 C_kit) * Real.exp (portion l * A_q) := by ring
      _ = Real.exp (W₀ + portion l * A_q) := by
          rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le hCW_ge)]
  have hw_eq : (F_q.D PUnit.unit).width F₀.b Y_q F₀.ℓ =
      multiLeaf_archWidth r F₀ + A_q := by
    dsimp only [Y_q, multiLeaf_archWidth, F_q]
    rw [circuitWidth_add_eq F₀.b F₀.ℓ (fun _ => W₀) (fun l => portion l * A_q)]
    rw [← Finset.sum_mul, Erdos137.Up.portions J₀ Z, one_mul]
  let G := F_empty.append F_q.b PUnit.unit (F_q.D PUnit.unit) (F_q.pos PUnit.unit) F_q.slack
    (multiLeafRaw_typed r f a₀ b₀ PUnit.unit)
  have hG : ∀ (u : G.work.Y) (j : Fin n),
      Within F₀.b (multiLeaf_archWidth r F₀ + A_q) (G.out PUnit.unit u j) := by
    intro u j
    have hob : Within F₀.b (Circuit.width F₀.b Y_q F₀.ℓ (F_q.D PUnit.unit))
        (G.out PUnit.unit u j) := by
      simp only [G, Fleet.append, ite_true]
      exact Circuit.output_bound F₀.b (F_q.pos PUnit.unit) F_q.slack hYq_nn
        (F_q.D PUnit.unit)
        (through_typed (multiLeafRaw_typed r f a₀ b₀ PUnit.unit) F_empty.work)
        hy u j
    rw [hw_eq] at hob
    exact hob
  have hU : insert PUnit.unit (∅ : Finset PUnit.{1}) = univ := by ext x; cases x; simp
  change ∀ (y : (hU ▸ G).work.Y) (i : Fin n),
    Within F₀.b (multiLeaf_archWidth r F₀ + A_q) ((hU ▸ G).out PUnit.unit y i)
  exact eqRec_fleet_within hU G F₀.b (multiLeaf_archWidth r F₀ + A_q) PUnit.unit hG

/-- Exact per-coordinate archimedean bound on `‖τ ((multiLeaf_var_page r F₀ a₀ b₀).value z q i)‖`
derived from `Pool.Kit.signal_arch` at `(a₀ q, b₀ q)` and `Circuit.output_bound`. -/
theorem multiLeaf_var_signal_arch {K Q' S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype Q'] {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e : ℝ} {H_f : Q' → ℝ} {f : Q' → Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁]
    (F₀ : ∀ q : Q', Factory K S₁ PUnit.{1} n e (fun _ => H_f q) portion (fun l _ => f q l) 0 univ J)
    (a₀ b₀ : Q' → ℕ)
    (z : (multiLeaf_var_page r F₀ a₀ b₀).Ω) (q : Q') (i : Fin n) (τ : K →+* ℂ) :
    ‖τ ((multiLeaf_var_page r F₀ a₀ b₀).value z q i)‖ ≤
      (∑ s : S₁, ‖τ (((F₀ q).b s : 𝓞 K) : K)‖) *
        Real.exp (multiLeaf_archWidth r (F₀ q) +
          Pool.amount v T n (Pool.denom J₀ Z * d_kit)
            (Pool.denom J₀ Z * a₀ q) (Pool.denom J₀ Z * b₀ q)) := by
  rw [multiLeaf_var_page_value]
  exact within_norm_le_var (F₀ q).b (multiLeafFleet_within r (F₀ q) (a₀ q) (b₀ q) (z q) i) τ

private theorem expect_pi_coord_var {Q' : Type} [Fintype Q']
    {X : Q' → Type} [∀ q, Finite (X q)] [∀ q, Nonempty (X q)]
    (q₀ : Q') (g : X q₀ → ℝ) :
    (letI := Fintype.ofFinite (∀ q, X q); 𝔼 x : (∀ q, X q), g (x q₀)) =
      (letI := Fintype.ofFinite (X q₀); 𝔼 y : X q₀, g y) := by
  have _ : ∀ q, Fintype (X q) := fun q => Fintype.ofFinite (X q)
  let e := (Equiv.piSplitAt q₀ X).symm
  have hsum : (∑ x : (∀ q, X q), g (x q₀)) =
      (Fintype.card (∀ q : {q // q ≠ q₀}, X q.1) : ℝ) * ∑ y : X q₀, g y := by
    rw [← Fintype.sum_equiv e (fun p => g p.1) (fun x => g (x q₀)) fun p => by simp [e]]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card (∀ q, X q) : ℝ) =
      (Fintype.card (∀ q : {q // q ≠ q₀}, X q.1) : ℝ) * (Fintype.card (X q₀) : ℝ) := by
    rw [← Fintype.card_congr e, Fintype.card_prod]
    push_cast
    ring
  have hrest_pos : (0 : ℝ) < Fintype.card (∀ q : {q // q ≠ q₀}, X q.1) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hbase : (𝔼 x : (∀ q, X q), g (x q₀)) = 𝔼 y : X q₀, g y := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum, hcard]
    field_simp [hrest_pos.ne']
  convert hbase

/-- Exact per-coordinate RMS signal power bound `(𝔼 x, Width.ms (r.signal l (a₀ q) (b₀ q) (x l))) ≤ ...`
via `Pool.Kit.signal_power` at `(a₀ q, b₀ q)`. -/
theorem multiLeaf_var_signal_power {K Q' : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : Q' → ℕ) (q : Q') (l : Leaves J₀ Z) :
    (letI := Fintype.ofFinite (MultiLeafInput r (a₀ q) (b₀ q))
     𝔼 x : MultiLeafInput r (a₀ q) (b₀ q), Width.ms (r.signal l (a₀ q) (b₀ q) (x l))) ≤
      Real.exp (portion l *
        Pool.amount v T n (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀ q)
          (Pool.denom J₀ Z * b₀ q) +
        Width.sphereTerm K + ε_kit) ^ 2 := by
  have hfin : ∀ l' : Leaves J₀ Z, Finite (Pool.Kit.Symbols (d := d_kit) l' v T n (a₀ q) (b₀ q)) :=
    fun l' => poolKit_symbols_finite (K := K) (T := T) (v := v) (J := J₀) (Z := Z) (n := n)
      (d := d_kit) l' (a₀ q) (b₀ q)
  have hne : ∀ l' : Leaves J₀ Z, Nonempty (Pool.Kit.Symbols (d := d_kit) l' v T n (a₀ q) (b₀ q)) :=
    fun _ => ⟨0⟩
  have heq := @expect_pi_coord_var (Leaves J₀ Z) inferInstance
    (fun l' => Pool.Kit.Symbols (d := d_kit) l' v T n (a₀ q) (b₀ q)) hfin hne
    l (fun s => Width.ms (r.signal l (a₀ q) (b₀ q) s))
  have hcast :
      (letI := Fintype.ofFinite (MultiLeafInput r (a₀ q) (b₀ q))
       𝔼 x : MultiLeafInput r (a₀ q) (b₀ q), Width.ms (r.signal l (a₀ q) (b₀ q) (x l))) =
      (letI := Fintype.ofFinite (Pool.Kit.Symbols (d := d_kit) l v T n (a₀ q) (b₀ q))
       𝔼 s : Pool.Kit.Symbols (d := d_kit) l v T n (a₀ q) (b₀ q), Width.ms (r.signal l (a₀ q) (b₀ q) s)) := by
    convert heq
  rw [hcast]
  have : NeZero (Pool.Kit.low l v T (a₀ q) (b₀ q)) := ⟨(Pool.modulus_pos v T _ _).ne'⟩
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  let _ : Fintype (ModO K (Pool.Kit.low l v T (a₀ q) (b₀ q))) := Fintype.ofFinite _
  let _ : Fintype (ModO K v.resPrime.val) := Fintype.ofFinite _
  have hsp := r.signal_power l (a₀ q) (b₀ q)
  convert hsp

/-- Coordinate product lift of `multiLeaf_var_signal_power` over `∀ q, MultiLeafInput r (a₀ q) (b₀ q)`. -/
theorem multiLeaf_var_pi_signal_power {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : Q' → ℕ) (q : Q') (l : Leaves J₀ Z) :
    (letI := Fintype.ofFinite (∀ q', MultiLeafInput r (a₀ q') (b₀ q'))
     𝔼 x : (∀ q', MultiLeafInput r (a₀ q') (b₀ q')),
       Width.ms (r.signal l (a₀ q) (b₀ q) (x q l))) ≤
      Real.exp (portion l *
        Pool.amount v T n (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀ q)
          (Pool.denom J₀ Z * b₀ q) +
        Width.sphereTerm K + ε_kit) ^ 2 := by
  have _ : ∀ q', Finite (MultiLeafInput r (a₀ q') (b₀ q')) :=
    fun q' => multiLeafInput_finite r (a₀ q') (b₀ q')
  have _ : ∀ q', Nonempty (MultiLeafInput r (a₀ q') (b₀ q')) :=
    fun q' => multiLeafInput_nonempty r (a₀ q') (b₀ q')
  have heq := expect_pi_coord_var (X := fun q' => MultiLeafInput r (a₀ q') (b₀ q'))
    q (fun sym => Width.ms (r.signal l (a₀ q) (b₀ q) (sym l)))
  have hcast :
      (letI := Fintype.ofFinite (∀ q', MultiLeafInput r (a₀ q') (b₀ q'))
       𝔼 x : (∀ q', MultiLeafInput r (a₀ q') (b₀ q')),
         Width.ms (r.signal l (a₀ q) (b₀ q) (x q l))) =
      (letI := Fintype.ofFinite (MultiLeafInput r (a₀ q) (b₀ q))
       𝔼 sym : MultiLeafInput r (a₀ q) (b₀ q), Width.ms (r.signal l (a₀ q) (b₀ q) (sym l))) := by
    convert heq
  rw [hcast]
  exact multiLeaf_var_signal_power r a₀ b₀ q l

/-- Leaf tap read at coordinate `q` on `multiLeafEnv r (f q) (a₀ q) (b₀ q)`. -/
def varLeaves {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ)
    {v' : FinPlace K} {κ : ℝ} (M : ScaledModel v' κ) (h : ℝ) :
    Read M.series (fun _ => multiLeafEnv r f a₀ b₀) :=
  Finset.univ.sup fun l : Leaves J₀ Z =>
    Read.tap (Cone.up h) (fun _ (sym : MultiLeafInput r a₀ b₀) => sym l)

/-- Coordinate-level `leaves.UB` upper bound at `(a₀ q, b₀ q)`:
`(varLeaves ...).UB ⊥ (Asymptotic.const M.U (h * (J.mass * r.ctx.logSize (varExt r a₀ b₀ q))))`. -/
theorem multiLeaf_var_leaf_entropy_ub {K Q' : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Q' → Leaves J₀ Z → Sector) {J : Sector} (hf_mass : ∀ q l, (f q l).mass = J.mass)
    (a₀ b₀ : Q' → ℕ) (q : Q')
    {v' : FinPlace K} {κ : ℝ} (M : ScaledModel v' κ) {h : ℝ} (hh : 0 ≤ h) :
    (varLeaves r (f q) (a₀ q) (b₀ q) M h).UB ⊥
      (Asymptotic.const M.U (h * (J.mass * r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q))))) := by
  have _ := multiLeafInput_finite r (a₀ q) (b₀ q)
  have _ := multiLeafInput_nonempty r (a₀ q) (b₀ q)
  have hsum_ent : h * (J.mass * r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q))) =
      ∑ l : Leaves J₀ Z, h * (J.mass * r.ctx.logSize (Pool.Kit.extent l T n d_kit (a₀ q) (b₀ q))) := by
    rw [← multiLeaf_sum_leaf_logSize r (a₀ q) (b₀ q), Finset.mul_sum, Finset.mul_sum]
  rw [hsum_ent, varLeaves, map_sum (Asymptotic.const M.U)]
  refine Read.UB.mono (Read.ub_finset_sup (S := fun _ => ⊥) ?_) le_rfl
    (Finset.sup_le fun _ _ => le_rfl)
  intro l _
  have htyp : (multiLeafEnv r (f q) (a₀ q) (b₀ q)).Typed (f q l) (fun sym => sym l) :=
    fun _ _ hrel => hrel l le_rfl
  have htap := Read.tap_ub (A := fun _ => multiLeafEnv r (f q) (a₀ q) (b₀ q))
    (L := M.series) (Cone.up h) 0 (.of_forall fun _ => htyp)
  have hrange : (Set.range (fun sym : MultiLeafInput r (a₀ q) (b₀ q) => sym l)).ncard =
      Nat.card (Pool.Kit.Symbols (d := d_kit) l v T n (a₀ q) (b₀ q)) := by
    have hr_univ : Set.range (fun sym : MultiLeafInput r (a₀ q) (b₀ q) => sym l) = Set.univ := by
      ext s
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨Function.update (fun _ => 0) l s, Function.update_self ..⟩
    rw [hr_univ, Set.ncard_univ]
  have hcard : Nat.card (Pool.Kit.Symbols (d := d_kit) l v T n (a₀ q) (b₀ q)) =
      Nat.card (PUnit.{1} → r.ctx.Global r.hn (Pool.Kit.extent l T n d_kit (a₀ q) (b₀ q))) := by
    rw [Nat.card_congr (r.places l (a₀ q) (b₀ q))]
    exact (Nat.card_congr (Equiv.funUnique PUnit.{1}
      (r.ctx.Global r.hn (Pool.Kit.extent l T n d_kit (a₀ q) (b₀ q))))).symm
  have hlog : Real.log (Set.range (fun sym : MultiLeafInput r (a₀ q) (b₀ q) => sym l)).ncard =
      r.ctx.logSize (Pool.Kit.extent l T n d_kit (a₀ q) (b₀ q)) := by
    rw [hrange, hcard]
    have hc := r.ctx.card_all r.hn (Pool.Kit.extent l T n d_kit (a₀ q) (b₀ q)) PUnit.{1}
    rwa [Fintype.card_unique, Nat.cast_one, one_mul] at hc
  have hconst_w : (f q l).width (fun _ => max h 0) = h * J.mass := by
    rw [max_eq_left hh, Sector.width_const, hf_mass q l, mul_comm]
  simpa only [Read.tap_zero, Cone.temp_up, Cone.temp_zero, sub_zero,
    hconst_w, hlog, Asymptotic.mk_const, mul_assoc] using htap

/-- Per-coordinate `Cold.UB` upper bound for `multiLeaf_startPage` + arbitrary coordinate query `r_q`
at temperature `≤ h` (analog of `det_high_bound`, supporting zero modulus `m = 0` via `term_depth`). -/
theorem multiLeaf_var_coord_high_ub {K S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e H_f h : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (hf_mass : ∀ l, (f l).mass = J.mass)
    (a₀ b₀ : ℕ)
    {v' : FinPlace K} {κ : ℝ} (M : ScaledModel v' κ)
    (hh : 0 ≤ h) (hu : h ≤ H_f)
    {R : Type} [Fintype R] (r_q : R → Query K (PUnit.{1} → Vec K n) J)
    (hr : ∀ j, (r_q j).t ≤ h) :
    let fleet := multiLeafFleet r F₀ a₀ b₀
    let p₀ := multiLeaf_startPage r F₀ a₀ b₀
    ((p₀.marker + Prior.outputs r_q p₀.typed).read M).UB ⊥
      (Asymptotic.const M.U (p₀.base + fleet.work.err +
        h * (J.mass * r.ctx.logSize (poolKit_fullExtent r a₀ b₀)))) := by
  let _ := multiLeafInput_finite r a₀ b₀
  let _ := multiLeafInput_nonempty r a₀ b₀
  let fleet := multiLeafFleet r F₀ a₀ b₀
  let p₀ := multiLeaf_startPage r F₀ a₀ b₀
  have h1 := (multiLeaf_var_leaf_entropy_ub r (fun _ => f) (fun _ => hf_mass)
      (fun _ : PUnit.{1} => a₀) (fun _ : PUnit.{1} => b₀) PUnit.unit M hh).comap
        (Filter.Eventually.of_forall fun _ => fleet.work.loc)
  rw [Read.comap_bot (Filter.Eventually.of_forall fun _ => fleet.work.loc)] at h1
  have h2 : (fleet.work.aux.read M).UB ⊥ (Asymptotic.const M.U (fleet.work.base + fleet.work.err)) :=
    (multiLeafFleet_robust r F₀ a₀ b₀).high M
  have hb := h1.sup h2
  rw [sup_bot_eq, ← map_add (Asymptotic.const M.U)] at hb
  refine hb.mono ?_ le_rfl |>.weaken (Asymptotic.const_le.mpr (by
    have hbase : p₀.base = fleet.work.base := by
      change fleet.work.base + 0 = fleet.work.base
      ring
    rw [hbase]
    dsimp only [fleet]
    linarith))
  change ((0 : Test K (multiLeafEnv r f a₀ b₀)).pull fleet.work.loc + fleet.work.aux +
      Prior.outputs r_q (Prior.vector_typed fleet)).read M ≤ _
  rw [map_zero, zero_add, Test.read_add]
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hlv, ha⟩ := World.sees_sup.mp hz
  obtain ⟨hz₀, hlf⟩ := (World.sees_comap (.of_forall fun _ => fleet.work.loc)).mp hlv
  refine World.sees_sup.mpr ⟨ha, (Prior.read_outputs r_q (Prior.vector_typed fleet) hz₀).mpr fun j => ?_⟩
  have hterm := (multiLeafFleet_verified r F₀ a₀ b₀) M W z (by rw [Test.scale_one]; exact ha)
    PUnit.unit (Finset.mem_univ PUnit.unit)
  have hu0 : h ≤ levelTop H_f 0 := by simpa [levelTop] using hu
  have hleaf_at : ∀ l ∈ (Finset.univ : Finset (Leaves J₀ Z)),
      W.At (Cone.up h) (fun i w => r.signal l a₀ b₀ (fleet.work.proj (z i w) l)) := by
    intro l hl
    have hlat : W.At (Cone.up h) (fun i w => fleet.work.proj (z i w) l) :=
      (World.sees_tap.mp ((World.sees_finset_sup.mp hlf).2 l hl)).2
    exact hlat.map (fun _ sym => r.signal l a₀ b₀ sym)
  have hv_vec : W.At (Cone.up h) (fun i w => Prior.vector fleet (z i w)) := by
    refine World.at_pi.mpr fun _ => ?_
    exact Erdos137.Scalar.Frame.Cold.Prior.Output.term_depth hh hu0 hterm hleaf_at
  exact World.hasTapMod_of_at
    ((hz₀.typed (.of_forall fun _ => Prior.vector_typed fleet)).map (fun _ => (r_q j).g) |>.mono (r_q j).narrow)
    (hz₀.zero.map (fun _ x => (r_q j).g (Prior.vector fleet x)))
    (hv_vec.map (fun _ => (r_q j).g))
    (fun _ _ => by simpa using hr j)

/-- Fast induction-free `read_testPi_ub` helper using `Test.read_sum` + `Read.ub_finset_sup`. -/
theorem read_testPi_ub_var {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Cone.Env (X_q q)} {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    (t : ∀ q, WindowPrice.Test K (A_q q)) (f : Q' → ℝ)
    (ht : ∀ q, ((t q).read L).UB ⊥ (Asymptotic.const L.U (f q))) :
    ((testPi t).read L).UB ⊥ (Asymptotic.const L.U (∑ q, f q)) := by
  unfold testPi
  rw [Test.read_sum, map_sum (Asymptotic.const L.U)]
  refine Read.UB.mono (Read.ub_finset_sup (d := Finset.univ) (S := fun _ => ⊥) fun q _ => ?_)
    le_rfl (Finset.sup_le fun _ _ => le_rfl)
  rw [Test.read_pull]
  have hq := (ht q).comap (.of_forall fun _ => localPi A_q q)
  rwa [Read.comap_bot (.of_forall fun _ => localPi A_q q)] at hq

private def coordModQueryVar {K : Type} [Field K] {n : ℕ} {J : Sector}
    (c : Fin n → Cut) (hc : ∀ u, J ≤ (c u).J) (k : ℕ) (top : ℝ) (u : Fin n) :
    Query K (PUnit.{1} → Vec K n) J where
  g := {
    toFun := fun v => v PUnit.unit u
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  cut := c u
  narrow := (hc u).trans (c u).le
  t := top
  m := k

/-- Summed `Cold.UB` upper bound for `multiLeaf_var_page` with `modrow c hc 0 top` (for `Upper.high`). -/
theorem multiLeaf_var_pi_modrow_high_ub {K S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z G n b d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z b d_kit C_kit ε_kit)
    {e : ℝ} {H_f : (Fin G → Fin n) → ℝ} {f : (Fin G → Fin n) → Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁]
    (F₀ : ∀ q : Fin G → Fin n,
      Factory K S₁ PUnit.{1} b e (fun _ => H_f q) portion (fun l _ => f q l) 0 univ J)
    (hf_mass : ∀ q l, (f q l).mass = J.mass)
    (a₀ b₀ : (Fin G → Fin n) → ℕ)
    {v' : FinPlace K} {κ : ℝ} (M : ScaledModel v' κ)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J) {top : ℝ} (htop : 0 ≤ top) (hu : ∀ q, top ≤ H_f q) :
    let p_pi := multiLeaf_var_page r F₀ a₀ b₀
    ((p_pi.marker + Prior.outputs (modrow c hc 0 top) p_pi.typed).read M).UB ⊥
      (Asymptotic.const M.U (p_pi.base +
        (∑ q : Fin G → Fin n, (multiLeafFleet r (F₀ q) (a₀ q) (b₀ q)).work.err) +
        top * (J.mass * ∑ q : Fin G → Fin n, r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q))))) := by
  intro p_pi
  have _ : ∀ q, Finite (MultiLeafInput r (a₀ q) (b₀ q)) :=
    fun q => multiLeafInput_finite r (a₀ q) (b₀ q)
  have _ : ∀ q, Nonempty (MultiLeafInput r (a₀ q) (b₀ q)) :=
    fun q => multiLeafInput_nonempty r (a₀ q) (b₀ q)
  let p_coord : (Fin G → Fin n) → Prior.Page K PUnit.{1} b J :=
    fun q => multiLeaf_startPage r (F₀ q) (a₀ q) (b₀ q)
  have heq :
      p_pi.marker + Prior.outputs (modrow c hc 0 top) p_pi.typed =
        testPi (fun q : Fin G → Fin n =>
          (p_coord q).marker + Prior.outputs (coordModQueryVar c hc 0 top) (p_coord q).typed) := by
    have ho :
        (Prior.outputs (modrow c hc 0 top) p_pi.typed :
            WindowPrice.Test K (Env.pi fun q => (p_coord q).env)) =
        testPi (fun q : Fin G → Fin n =>
          Prior.outputs (coordModQueryVar c hc 0 top) (p_coord q).typed) := by
      unfold Prior.outputs testPi
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      change _ = (WindowPrice.Test.pull
          (localPi (fun q' : Fin G → Fin n => (p_coord q').env) q))
        (WindowPrice.Test.tap _ top)
      have hpull : ∀ {X Y : Type} {A : Cone.Env X} {E : Cone.Env Y} {g' : Y → X} (hg' : E.Local A g')
          (tp : Tap K A) (t : ℝ),
          (WindowPrice.Test.pull hg') (WindowPrice.Test.tap tp t) = WindowPrice.Test.tap (tp.pull hg') t :=
        fun _ _ _ => rfl
      rw [hpull]
      exact congrArg (fun z => WindowPrice.Test.run (.tap z) top) (Tap.ext rfl rfl rfl)
    show (testPi (fun q : Fin G → Fin n => (p_coord q).marker) :
          WindowPrice.Test K (Env.pi fun q => (p_coord q).env)) +
        (Prior.outputs (modrow c hc 0 top) p_pi.typed :
          WindowPrice.Test K (Env.pi fun q => (p_coord q).env)) = _
    rw [ho]
    exact testPi_add_var _ _
  rw [heq]
  have hub := read_testPi_ub_var M
    (fun q => (p_coord q).marker + Prior.outputs (coordModQueryVar c hc 0 top) (p_coord q).typed)
    (fun q => (p_coord q).base + (multiLeafFleet r (F₀ q) (a₀ q) (b₀ q)).work.err +
      top * (J.mass * r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q))))
    (fun q => multiLeaf_var_coord_high_ub r (F₀ q) (hf_mass q) (a₀ q) (b₀ q) M
      htop (hu q) (coordModQueryVar c hc 0 top) (fun _ => le_rfl))
  refine hub.weaken (Asymptotic.const_le.mpr (le_of_eq ?_))
  have hp_base : p_pi.base = ∑ q : Fin G → Fin n, (p_coord q).base := rfl
  simp only [Finset.sum_add_distrib, hp_base, ← Finset.mul_sum]

/-- Direct coded `Cold.UB` upper bound on `Prior.outputs (varAsk ...)` via `coded_le` + `Read.tap_ub`,
requiring only `0 ≤ h` (bounded by `h * (J.mass * ∑ q, r.ctx.logSize (varExt r a₀ b₀ q))`). -/
theorem multiLeaf_var_coded_entropy_ub {K Q' S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype Q'] {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e : ℝ} {H_f : Q' → ℝ} {f : Q' → Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁]
    (F₀ : ∀ q : Q', Factory K S₁ PUnit.{1} n e (fun _ => H_f q) portion (fun l _ => f q l) 0 univ J)
    (a₀ b₀ : Q' → ℕ)
    {v' : FinPlace K} {κ : ℝ} (M : ScaledModel v' κ) {h : ℝ} (hh : 0 ≤ h) :
    let p_pi := multiLeaf_var_page r F₀ a₀ b₀
    let uQ := varAsk K Q' n J (varUMod r a₀ b₀) h
    ((Prior.outputs uQ p_pi.typed).read M).UB ⊥
      (Asymptotic.const M.U (h * (J.mass * ∑ q : Q', r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q))))) := by
  intro p_pi uQ
  have _ := varGlobal_finite r a₀ b₀
  have _ := p_pi.fin
  have _ := p_pi.ne
  have hcode : (Prior.outputs uQ p_pi.typed).read M ≤
      Read.tap (Cone.up h) (fun _ => varAll r Q' a₀ b₀ ∘ p_pi.value) :=
    coded_le p_pi.typed (varAll r Q' a₀ b₀) uQ (varCoded r a₀ b₀ J h)
  have htyp : p_pi.env.Typed J (varAll r Q' a₀ b₀ ∘ p_pi.value) :=
    p_pi.typed.post (varAll r Q' a₀ b₀)
  have htap := Read.tap_ub (A := fun _ => p_pi.env) (L := M.series) (Cone.up h) 0
    (.of_forall fun _ => htyp)
  have hncard : (Set.range (varAll r Q' a₀ b₀ ∘ p_pi.value)).ncard ≤
      Nat.card (varGlobal r a₀ b₀) := by
    have hs := Set.ncard_le_ncard (Set.subset_univ (Set.range (varAll r Q' a₀ b₀ ∘ p_pi.value)))
      (Set.toFinite _)
    rwa [Set.ncard_univ] at hs
  have hne_r : (Set.range (varAll r Q' a₀ b₀ ∘ p_pi.value)).Nonempty :=
    ⟨_, ⟨Classical.arbitrary p_pi.Ω, rfl⟩⟩
  have hpos_r : (0 : ℝ) < (Set.range (varAll r Q' a₀ b₀ ∘ p_pi.value)).ncard := by
    exact_mod_cast Nat.pos_of_ne_zero (mt (Set.ncard_eq_zero (hs := Set.toFinite _)).mp hne_r.ne_empty)
  have hlog : Real.log (Set.range (varAll r Q' a₀ b₀ ∘ p_pi.value)).ncard ≤
      ∑ q : Q', r.ctx.logSize (poolKit_fullExtent r (a₀ q) (b₀ q)) := by
    rw [← multiLeaf_var_logSize r a₀ b₀]
    exact Real.log_le_log hpos_r (by exact_mod_cast hncard)
  have hconst_w : J.width (fun _ => max h 0) = h * J.mass := by
    rw [max_eq_left hh, Sector.width_const, mul_comm]
  have htap' : (Read.tap (Cone.up h) (fun _ => varAll r Q' a₀ b₀ ∘ p_pi.value) :
      Read M.series (fun _ => p_pi.env)).UB ⊥
      (Asymptotic.const M.U (h * J.mass * Real.log (Set.range (varAll r Q' a₀ b₀ ∘ p_pi.value)).ncard)) := by
    simpa only [Read.tap_zero, Cone.temp_up, Cone.temp_zero, sub_zero,
      hconst_w, Asymptotic.mk_const] using htap
  refine (htap'.mono hcode le_rfl).weaken (Asymptotic.const_le.mpr ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hh J.mass_pos.le)

end

end Erdos137.FinalOpen

#print axioms Erdos137.FinalOpen.varGlobal_finite
#print axioms Erdos137.FinalOpen.varAll_surj
#print axioms Erdos137.FinalOpen.varCoded
#print axioms Erdos137.FinalOpen.varFirst
#print axioms Erdos137.FinalOpen.multiLeaf_var_logSize
#print axioms Erdos137.FinalOpen.multiLeaf_amount_eq_logSize
#print axioms Erdos137.FinalOpen.multiLeaf_var_page
#print axioms Erdos137.FinalOpen.multiLeaf_var_net
#print axioms Erdos137.FinalOpen.multiLeaf_var_lowerStart
#print axioms Erdos137.FinalOpen.multiLeaf_var_sheet_start
#print axioms Erdos137.FinalOpen.multiLeaf_var_sheet_seed
#print axioms Erdos137.FinalOpen.multiLeaf_var_leaf_arch
#print axioms Erdos137.FinalOpen.multiLeaf_var_signal_arch
#print axioms Erdos137.FinalOpen.multiLeaf_var_signal_power
#print axioms Erdos137.FinalOpen.multiLeaf_var_pi_signal_power
#print axioms Erdos137.FinalOpen.multiLeaf_var_leaf_entropy_ub
#print axioms Erdos137.FinalOpen.multiLeaf_var_coord_high_ub
#print axioms Erdos137.FinalOpen.multiLeaf_var_pi_modrow_high_ub
#print axioms Erdos137.FinalOpen.multiLeaf_var_coded_entropy_ub
