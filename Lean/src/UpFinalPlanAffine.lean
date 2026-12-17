import UpFinalPlanPi
import UpChebRealCycle
import UpChebRealFiller
import UpChebRealAllocation
import UpJetMarkGrid
import UpJetMarkPass
import UpJetMarkWindows
import UpTensorJoinMarks
import ScalarFrameEndGrouped
import ScalarFrameCarryInput

namespace Erdos137.FinalPlan

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Up.Calendar Erdos137.Up
open Erdos137.Calibration.Edge.Joint
open Real
open scoped Classical BigOperators

noncomputable section
set_option autoImplicit false

/-! ## Section 1: Affine Expansion and Norm Bounds for `Output.play` -/

section AffinePlay

def basisSum (K : Type) [Field K] [NumberField K] (τ : K →+* ℂ) : ℝ :=
  ∑ i, ‖τ ((RingOfIntegers.basis K i : 𝓞 K) : K)‖

theorem basisSum_nonneg (K : Type) [Field K] [NumberField K] (τ : K →+* ℂ) :
    0 ≤ basisSum K τ :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem within_of_norm_bound {K : Type} [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : 𝓞 K) (W : ℝ),
      (∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ exp W) →
      Within (RingOfIntegers.basis K) (log C + W) x := by
  obtain ⟨C, hC, h⟩ := Carry.coordinate_bound K
  refine ⟨C, hC, fun x W hx i => ?_⟩
  rw [exp_add, exp_log (lt_of_lt_of_le zero_lt_one hC)]
  exact h x (exp W) hx i

theorem play_nil {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) :
    Output.play u ([] : List (Pass K ι p t)) = u := rfl

theorem play_cons {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) (a : Pass K ι p t) (ds : List (Pass K ι p t)) :
    Output.play u (a :: ds) = Output.play (Output.append u a) ds := rfl

theorem play_append {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) (ds₁ ds₂ : List (Pass K ι p t)) :
    Output.play u (ds₁ ++ ds₂) = Output.play (Output.play u ds₁) ds₂ := by
  simp [Output.play, List.foldl_append]

private theorem tape_norm_congr {K ι : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t : ℝ} {u₁ u₂ : Tape K ι S t} (h : u₁ = u₂)
    (j : ι) (τ : K →+* ℂ) {R : ℝ}
    (hb : ∀ y : u₂.X, ‖τ ((u₂.f j y : 𝓞 K) : K)‖ ≤ R) :
    ∀ x : u₁.X, ‖τ ((u₁.f j x : 𝓞 K) : K)‖ ≤ R := by
  subst h
  exact hb

def playFactor {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} :
    List (Pass K ι p t) → ι → 𝓞 K
  | [], _ => 1
  | a :: ds, j => playFactor ds j * (a.s j).factor

theorem playFactor_nil {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} (j : ι) :
    playFactor ([] : List (Pass K ι p t)) j = 1 := rfl

theorem playFactor_cons {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (a : Pass K ι p t) (ds : List (Pass K ι p t)) (j : ι) :
    playFactor (a :: ds) j = playFactor ds j * (a.s j).factor := rfl

theorem playFactor_append {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (ds₁ ds₂ : List (Pass K ι p t)) (j : ι) :
    playFactor (ds₁ ++ ds₂) j = playFactor ds₂ j * playFactor ds₁ j := by
  induction ds₁ with
  | nil => simp [playFactor]
  | cons a ds₁ ih =>
    simp only [List.cons_append, playFactor, ih, mul_assoc]

theorem playFactor_single {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (a : Pass K ι p t) (j : ι) :
    playFactor [a] j = (a.s j).factor := by
  simp [playFactor]

def playProj {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} :
    ∀ (u : Tape K ι S t) (ds : List (Pass K ι p t)), (Output.play u ds).X → u.X
  | _, [], x => x
  | u, a :: ds, x => (playProj (Output.append u a) ds x).1

def playErr {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} :
    ∀ (u : Tape K ι S t) (ds : List (Pass K ι p t)), ι → (Output.play u ds).X → 𝓞 K
  | _, [], _, _ => 0
  | u, a :: ds, j, x =>
    playFactor ds j * (a.s j).lift ((playProj (Output.append u a) ds x).2 j) +
      playErr (Output.append u a) ds j x

theorem play_affine {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) (ds : List (Pass K ι p t)) (j : ι) (x : (Output.play u ds).X) :
    (Output.play u ds).f j x =
      playFactor ds j * u.f j (playProj u ds x) + playErr u ds j x := by
  induction ds generalizing u with
  | nil =>
    simp [playFactor, playProj, playErr, play_nil]
  | cons a ds ih =>
    have hcons := ih (Output.append u a) x
    change (Output.play (Output.append u a) ds).f j x = _
    rw [hcons]
    have hstep : (Output.append u a).f j (playProj (Output.append u a) ds x) =
        (a.s j).factor * u.f j (playProj (Output.append u a) ds x).1 +
          (a.s j).lift ((playProj (Output.append u a) ds x).2 j) := rfl
    rw [hstep, playFactor_cons, playProj, playErr]
    ring

theorem lift_norm_le {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (a : Pass K ι p t) (j : ι) (d : (a.s j).Digit) (τ : K →+* ℂ) :
    ‖τ (((a.s j).lift d : 𝓞 K) : K)‖ ≤ (a.v.resPrime.val : ℝ) * basisSum K τ := by
  have hd := inside_arch (RingOfIntegers.basis K) ((a.s j).lift_within d) τ
  have hp : (0 : ℝ) < a.v.resPrime.val := Nat.cast_pos.mpr a.v.resPrime.property.pos
  rw [Real.exp_log hp] at hd
  exact hd

theorem playErr_single_norm_le {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) (a : Pass K ι p t) (j : ι)
    (x : (Output.play u [a]).X) (τ : K →+* ℂ) :
    ‖τ ((playErr u [a] j x : 𝓞 K) : K)‖ ≤ (a.v.resPrime.val : ℝ) * basisSum K τ := by
  simp only [playErr, playFactor_nil, one_mul, add_zero]
  exact lift_norm_le a j _ τ

theorem playFactor_norm_le {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (ds : List (Pass K ι p t)) (j : ι) (τ : K →+* ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hfac : ∀ a ∈ ds, ‖τ (((a.s j).factor : 𝓞 K) : K)‖ ≤ M) :
    ‖τ ((playFactor ds j : 𝓞 K) : K)‖ ≤ M ^ ds.length := by
  induction ds with
  | nil => simp [playFactor]
  | cons a ds ih =>
    simp only [playFactor_cons, map_mul, norm_mul, List.length_cons, pow_succ]
    have ha := hfac a (List.mem_cons_self ..)
    have hds := ih (fun b hb => hfac b (List.mem_cons_of_mem a hb))
    exact mul_le_mul hds ha (norm_nonneg _) (pow_nonneg hM _)

theorem playErr_list_norm_le {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) (ds : List (Pass K ι p t)) (j : ι)
    (x : (Output.play u ds).X) (τ : K →+* ℂ) {M P_lim : ℝ}
    (hM : 1 ≤ M) (hP : 0 ≤ P_lim)
    (hfac : ∀ a ∈ ds, ‖τ (((a.s j).factor : 𝓞 K) : K)‖ ≤ M)
    (hp : ∀ a ∈ ds, (a.v.resPrime.val : ℝ) ≤ P_lim) :
    ‖τ ((playErr u ds j x : 𝓞 K) : K)‖ ≤
      (ds.length : ℝ) * M ^ ds.length * (P_lim * basisSum K τ) := by
  induction ds generalizing u with
  | nil =>
    simp [playErr]
  | cons a ds ih =>
    simp only [playErr, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hB0 : 0 ≤ P_lim * basisSum K τ := mul_nonneg hP (basisSum_nonneg K τ)
    have ha_fac : ∀ b ∈ ds, ‖τ (((b.s j).factor : 𝓞 K) : K)‖ ≤ M :=
      fun b hb => hfac b (List.mem_cons_of_mem a hb)
    have ha_p : ∀ b ∈ ds, (b.v.resPrime.val : ℝ) ≤ P_lim :=
      fun b hb => hp b (List.mem_cons_of_mem a hb)
    have hpf := playFactor_norm_le ds j τ hM0 ha_fac
    have hl := (lift_norm_le a j ((playProj (Output.append u a) ds x).2 j) τ).trans
      (mul_le_mul_of_nonneg_right (hp a (List.mem_cons_self ..)) (basisSum_nonneg K τ))
    have h1 : ‖τ ((playFactor ds j : 𝓞 K) : K) *
        τ (((a.s j).lift ((playProj (Output.append u a) ds x).2 j) : 𝓞 K) : K)‖ ≤
        M ^ ds.length * (P_lim * basisSum K τ) := by
      rw [norm_mul]
      exact mul_le_mul hpf hl (norm_nonneg _) (pow_nonneg hM0 _)
    have h2 := ih (Output.append u a) x ha_fac ha_p
    have hpow : M ^ ds.length ≤ M ^ (ds.length + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hM0 _) hM
    have h1' : M ^ ds.length * (P_lim * basisSum K τ) ≤
        M ^ (ds.length + 1) * (P_lim * basisSum K τ) :=
      mul_le_mul_of_nonneg_right hpow hB0
    have h2' : (ds.length : ℝ) * M ^ ds.length * (P_lim * basisSum K τ) ≤
        (ds.length : ℝ) * M ^ (ds.length + 1) * (P_lim * basisSum K τ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hB0
    simp only [map_add, map_mul]
    refine (norm_add_le _ _).trans ?_
    linarith only [h1, h1', h2, h2']

theorem play_blocks_factor_int {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (blocks : List (List (Pass K ι p t))) (j : ι)
    (hInt : ∀ B ∈ blocks, ∃ z : ℤ, 1 ≤ z.natAbs ∧ playFactor B j = (z : 𝓞 K)) :
    ∃ Z : ℤ, 1 ≤ Z.natAbs ∧ playFactor blocks.flatten j = (Z : 𝓞 K) ∧
      ∀ τ : K →+* ℂ, ‖τ ((playFactor blocks.flatten j : 𝓞 K) : K)‖ = |(Z : ℝ)| := by
  have hprod : ∃ Z : ℤ, 1 ≤ Z.natAbs ∧ playFactor blocks.flatten j = (Z : 𝓞 K) := by
    induction blocks with
    | nil =>
      exact ⟨1, le_rfl, by simp [playFactor]⟩
    | cons B bs ih =>
      obtain ⟨z₁, hz₁, hB⟩ := hInt B (List.mem_cons_self ..)
      obtain ⟨z₂, hz₂, hbs⟩ := ih (fun B' hB' => hInt B' (List.mem_cons_of_mem B hB'))
      refine ⟨z₂ * z₁, ?_, ?_⟩
      · rw [Int.natAbs_mul]
        exact Nat.mul_pos hz₂ hz₁
      · rw [List.flatten_cons, playFactor_append, hbs, hB, Int.cast_mul]
  obtain ⟨Z, hZ, hfac⟩ := hprod
  refine ⟨Z, hZ, hfac, fun τ => ?_⟩
  simp [hfac]

theorem play_blocks_norm_le {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u₀ : Tape K ι S t) (blocks : List (List (Pass K ι p t))) (j : ι) (τ : K →+* ℂ)
    (E : List (Pass K ι p t) → ℝ)
    (hE0 : ∀ B ∈ blocks, 0 ≤ E B)
    (hInt : ∀ B ∈ blocks, ∃ z : ℤ, 1 ≤ z.natAbs ∧ playFactor B j = (z : 𝓞 K))
    (hErr : ∀ B ∈ blocks, ∀ (u : Tape K ι S t) (x : (Output.play u B).X),
      ‖τ ((playErr u B j x : 𝓞 K) : K)‖ ≤ E B)
    {U₀ : ℝ} (hU : ∀ y : u₀.X, ‖τ ((u₀.f j y : 𝓞 K) : K)‖ ≤ U₀) :
    ∀ x : (Output.play u₀ blocks.flatten).X,
      ‖τ (((Output.play u₀ blocks.flatten).f j x : 𝓞 K) : K)‖ ≤
        ‖τ ((playFactor blocks.flatten j : 𝓞 K) : K)‖ * (U₀ + (blocks.map E).sum) := by
  induction blocks generalizing u₀ U₀ with
  | nil =>
    intro x
    simp only [List.flatten_nil, playFactor_nil, List.map_nil, List.sum_nil, add_zero,
      map_one, norm_one, one_mul]
    exact hU x
  | cons B bs ih =>
    have hE_B : 0 ≤ E B := hE0 B (List.mem_cons_self ..)
    have hE_bs : ∀ B' ∈ bs, 0 ≤ E B' := fun B' hB' => hE0 B' (List.mem_cons_of_mem B hB')
    have hE_bs_sum : 0 ≤ (bs.map E).sum :=
      List.sum_nonneg (by intro r hr; obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hr; exact hE_bs B' hB')
    obtain ⟨zB, hzB, hB_fac⟩ := hInt B (List.mem_cons_self ..)
    have hzB_ge_one : 1 ≤ ‖τ ((playFactor B j : 𝓞 K) : K)‖ := by
      have htmp : ‖τ ((playFactor B j : 𝓞 K) : K)‖ = |(zB : ℝ)| := by simp [hB_fac]
      rw [htmp]
      have hnz : zB ≠ 0 := fun h0 => by simp [h0] at hzB
      exact_mod_cast Int.one_le_abs hnz
    have hB_norm : ∀ y : (Output.play u₀ B).X,
        ‖τ (((Output.play u₀ B).f j y : 𝓞 K) : K)‖ ≤
          ‖τ ((playFactor B j : 𝓞 K) : K)‖ * U₀ + E B := by
      intro y
      rw [play_affine u₀ B j y]
      simp only [map_add, map_mul]
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ?_ (hErr B (List.mem_cons_self ..) u₀ y)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hU (playProj u₀ B y)) (norm_nonneg _)
    have hrec := ih (Output.play u₀ B) hE_bs
      (fun B' hB' => hInt B' (List.mem_cons_of_mem B hB'))
      (fun B' hB' => hErr B' (List.mem_cons_of_mem B hB')) hB_norm
    have hcongr := tape_norm_congr (play_append u₀ B bs.flatten) j τ hrec
    intro x
    refine (hcongr x).trans ?_
    rw [List.flatten_cons, List.map_cons, List.sum_cons, playFactor_append]
    simp only [map_mul, norm_mul]
    have hsum_le : E B + (bs.map E).sum ≤
        ‖τ ((playFactor B j : 𝓞 K) : K)‖ * (E B + (bs.map E).sum) :=
      le_mul_of_one_le_left (add_nonneg hE_B hE_bs_sum) hzB_ge_one
    have hinner : ‖τ ((playFactor B j : 𝓞 K) : K)‖ * U₀ + E B + (bs.map E).sum ≤
        ‖τ ((playFactor B j : 𝓞 K) : K)‖ * (U₀ + (E B + (bs.map E).sum)) := by
      linarith only [hsum_le]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hinner (norm_nonneg _)

end AffinePlay

/-! ## Section 2: `Circuit.width` Linearity and `detTapeFleet` Output Norm Bound -/

section CircuitWidth

theorem circuit_width_add_zero {K P Z : Type} [Field K] [Fintype Z]
    {n : ℕ} {e : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector} {d : ℕ}
    {T : Finset P} {J : Sector} (C : Circuit K P n e weight I d T J)
    (b : Module.Basis Z ℤ (𝓞 K)) (Y : P → ℝ) (ℓ : ℝ) :
    C.width b Y ℓ = (∑ l ∈ T, Y l) + C.width b (fun _ => 0) ℓ := by
  induction C with
  | leaf l _ _ M =>
    change Y l + Shadow.initial b M = _ + (0 + Shadow.initial b M)
    rw [Finset.sum_singleton]
    ring
  | @gate d T U a he hd C D B ih ik =>
    change C.width b Y ℓ + D.width b Y ℓ + Shadow.increment b B + ℓ + ℓ + ℓ =
      _ + (C.width b (fun _ => 0) ℓ + D.width b (fun _ => 0) ℓ + Shadow.increment b B + ℓ + ℓ + ℓ)
    rw [Finset.sum_union hd, ih, ik]
    ring

theorem detTapeFleet_out_norm_le {K ι P : Type} [Field K] [NumberField K]
    [Fintype ι]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t)
    (F : Factory K (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)
    (hFb : F.b = RingOfIntegers.basis K)
    {Y : P → ℝ} (hY : ∀ l, 0 ≤ Y l)
    (hy : ∀ l x i, Within F.b (Y l) (u.f (p PUnit.unit l i) x))
    (y : (detTapeFleet u F hs).work.Y) (i : Fin b) (τ : K →+* ℂ) :
    ‖τ (((detTapeFleet u F hs).out PUnit.unit y i : 𝓞 K) : K)‖ ≤
      basisSum K τ * exp ((∑ l ∈ T, Y l) + (F.D PUnit.unit).width F.b (fun _ => 0) F.ℓ) := by
  have hw := detTapeFleet_out_within u F hs hY hy y i
  rw [circuit_width_add_zero] at hw
  have hn := within_norm_le F.b hw τ
  have hsum : (∑ s : Module.Free.ChooseBasisIndex ℤ (𝓞 K), ‖τ ((F.b s : 𝓞 K) : K)‖) =
      basisSum K τ := by
    rw [hFb]
    rfl
  rwa [hsum] at hn

end CircuitWidth

/-! ## Section 3: Cycle Filler Passes and Completion Passes -/

section CycleAndCompletion

abbrev CycleIx {ι : Type} (y₀ j : ι) : Type := PLift (j = y₀)

theorem cycleIx_card_le_one {ι : Type} (y₀ j : ι) : Fintype.card (CycleIx y₀ j) ≤ 1 := by
  rw [Fintype.card_le_one_iff]
  rintro ⟨h₁⟩ ⟨h₂⟩
  rfl

theorem cycleStepAt_principal {K ι : Type} [Field K] [NumberField K]
    {v : FinPlace K} {a : 𝓞 K} (ha : Ideal.span {a} = v.asIdeal)
    (y₀ : ι) (g d : Gal(K/ℚ)) (j : ι) :
    Ideal.span {if j = y₀ then d • a else (1 : 𝓞 K)} =
      ∏ _i : CycleIx y₀ j, (g⁻¹ • ((g * d) • v)).asIdeal := by
  have himg : (g⁻¹ • ((g * d) • v)).asIdeal = (d • v).asIdeal := by
    rw [mul_smul, inv_smul_smul]
  by_cases hj : j = y₀
  · let _huniq : Unique (CycleIx y₀ j) := ⟨⟨⟨hj⟩⟩, fun ⟨_⟩ => rfl⟩
    simp [hj, himg, conjugate_span ha d]
  · let _hemp : IsEmpty (CycleIx y₀ j) := ⟨fun ⟨h⟩ => hj h⟩
    simp [hj, Ideal.span_singleton_one]

def cycleStepAt {K ι : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {v : FinPlace K} {a : 𝓞 K}
    (he : v.e = 1) (hf : v.f = 1) (ha : Ideal.span {a} = v.asIdeal)
    (y₀ : ι) (g d : Gal(K/ℚ)) (j : ι) : Step ((g * d) • v) (CycleIx y₀ j) :=
  selectedStep
    (by simpa using he) (by simpa using hf)
    (fun _ => g) (fun ⟨_⟩ ⟨_⟩ _ => rfl)
    (if j = y₀ then d • a else 1)
    (cycleStepAt_principal ha y₀ g d j)

theorem cycleStepAt_factor {K ι : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {v : FinPlace K} {a : 𝓞 K}
    (he : v.e = 1) (hf : v.f = 1) (ha : Ideal.span {a} = v.asIdeal)
    (y₀ : ι) (g d : Gal(K/ℚ)) (j : ι) :
    (cycleStepAt he hf ha y₀ g d j).factor = if j = y₀ then d • a else 1 := rfl

private theorem filler_low_aux {K ι : Type} [Field K] [NumberField K]
    {v : FinPlace K} {G : ℕ} (y₀ : ι) (t x_f w : ℝ)
    (ht : 0 < t) (hw : 0 < w)
    (hp1 : 1 ≤ log v.resPrime.val)
    (hlog_t : log t + w + eps G ≤ G) :
    ∀ (j : ι) (_i : CycleIx y₀ j),
      t * (padded G (interval x_f w hw)).hi ≤ exp (x_f + G) * log v.resPrime.val := by
  intro j _
  refine le_trans ?_ (le_mul_of_one_le_right (exp_pos _).le hp1)
  have hpos : 0 < t * (padded G (interval x_f w hw)).hi :=
    mul_pos ht (padded G (interval x_f w hw)).hi_pos
  rw [← log_le_log_iff hpos (exp_pos _), log_mul ht.ne' (padded G (interval x_f w hw)).hi_pos.ne',
    (padded_log G _).2, interval_length, show (interval x_f w hw).lo = exp x_f from rfl,
    log_exp, log_exp]
  linarith only [hlog_t]

def cyclePass {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} {a : 𝓞 K}
    (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    (ha : Ideal.span {a} = v.asIdeal)
    (y₀ : ι) (g d : Gal(K/ℚ))
    (m : P → 𝓞 K) (hm : ∀ q l i, m l = if p_fn q l i = y₀ then d • a else 1)
    {t w : ℝ} (x_f : ℝ) (ht : 0 < t)
    (hw : 0 < w) (hl : log v.resPrime.val ≤ w)
    (hp1 : 1 ≤ log v.resPrime.val)
    (hlog_t : log t + w + eps G ≤ G) :
    Pass K ι p_fn t where
  v := (g * d) • v
  ix := CycleIx y₀
  s := cycleStepAt he hf ha y₀ g d
  κ := exp (x_f + G)
  pos := exp_pos _
  unit := by simp [FinPlace.abv_smul, hu]
  m := m
  common := hm
  tiles := Alphabet.filler (G := G) (cycleStepAt he hf ha y₀ g d)
    (by simpa using he) (by simpa using hf) (fun _ _ => x_f) hw
    (by simpa using hl)
    (filler_low_aux (v := (g * d) • v) (G := G) y₀ t x_f w ht hw
      (by simpa using hp1) hlog_t)

private theorem eps_sq_le_eps (G : ℕ) : (eps G) ^ 2 ≤ eps G := by
  have h0 : 0 ≤ eps G := (eps_pos G).le
  have h1 : eps G ≤ 1 := by
    unfold eps
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (log G)])
  nlinarith only [h0, h1]

theorem cyclePass_fits {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} {a : 𝓞 K}
    (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    (ha : Ideal.span {a} = v.asIdeal)
    (y₀ : ι) (g d : Gal(K/ℚ))
    (m : P → 𝓞 K) (hm : ∀ q l i, m l = if p_fn q l i = y₀ then d • a else 1)
    {t w : ℝ} (x_f : ℝ) (ht : 0 < t)
    (hw : 0 < w) (hl : log v.resPrime.val ≤ w)
    (hp1 : 1 ≤ log v.resPrime.val)
    (hlog_t : log t + w + eps G ≤ G)
    (hup : w ≤ log v.resPrime.val + (eps G) ^ 2) :
    FitsPeriod (cyclePass p_fn he hf hu ha y₀ g d m hm x_f ht hw hl hp1 hlog_t).s
      (cyclePass p_fn he hf hu ha y₀ g d m hm x_f ht hw hl hp1 hlog_t).tiles (eps G) := by
  intro j i
  have hb := Alphabet.filler_budget (v := (g * d) • v) (G := G)
    (cycleStepAt he hf ha y₀ g d) (κ := exp (x_f + G)) (t := t)
    (by simpa using he) (by simpa using hf)
    (fun _ _ => x_f) hw (by simpa using hl)
    (filler_low_aux (v := (g * d) • v) (G := G) y₀ t x_f w ht hw (by simpa using hp1) hlog_t)
    j i (by simpa using hup)
  refine hb.trans ?_
  change _ ≤ log ((g * d) • v).resPrime.val + ((1 : ℕ) : ℝ) * (3 * eps G)
  have hsq := eps_sq_le_eps G
  rw [Nat.cast_one, one_mul]
  linarith only [hsq]

theorem cyclePass_lo {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} {a : 𝓞 K}
    (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    (ha : Ideal.span {a} = v.asIdeal)
    (y₀ : ι) (g d : Gal(K/ℚ))
    (m : P → 𝓞 K) (hm : ∀ q l i, m l = if p_fn q l i = y₀ then d • a else 1)
    {t w : ℝ} (x_f : ℝ) (ht : 0 < t)
    (hw : 0 < w) (hl : log v.resPrime.val ≤ w)
    (hp1 : 1 ≤ log v.resPrime.val)
    (hlog_t : log t + w + eps G ≤ G)
    (j : ι) (i : CycleIx y₀ j) (k : Fin 1) :
    x_f - eps G ≤ log ((cyclePass p_fn he hf hu ha y₀ g d m hm x_f ht hw hl hp1 hlog_t).tiles.B j i k).lo := by
  change x_f - eps G ≤ log (padded G (interval x_f w hw)).lo
  rw [(padded_log G _).1]
  change x_f - eps G ≤ log (exp x_f) - eps G
  rw [log_exp]

theorem cyclePass_hi {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} {a : 𝓞 K}
    (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    (ha : Ideal.span {a} = v.asIdeal)
    (y₀ : ι) (g d : Gal(K/ℚ))
    (m : P → 𝓞 K) (hm : ∀ q l i, m l = if p_fn q l i = y₀ then d • a else 1)
    {t w : ℝ} (x_f : ℝ) (ht : 0 < t)
    (hw : 0 < w) (hl : log v.resPrime.val ≤ w)
    (hp1 : 1 ≤ log v.resPrime.val)
    (hlog_t : log t + w + eps G ≤ G) :
    log (cyclePass p_fn he hf hu ha y₀ g d m hm x_f ht hw hl hp1 hlog_t).κ = x_f + G :=
  log_exp _

def cycleBlock {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} {a : 𝓞 K}
    (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    (ha : Ideal.span {a} = v.asIdeal)
    (y₀ : ι) (g : Gal(K/ℚ))
    (m : Gal(K/ℚ) → P → 𝓞 K) (hm : ∀ d q l i, m d l = if p_fn q l i = y₀ then d • a else 1)
    {t w : ℝ} (x_f : Gal(K/ℚ) → ℝ) (ht : 0 < t)
    (hw : 0 < w) (hl : log v.resPrime.val ≤ w)
    (hp1 : 1 ≤ log v.resPrime.val)
    (hlog_t : log t + w + eps G ≤ G) :
    List (Pass K ι p_fn t) :=
  (Finset.univ : Finset (Gal(K/ℚ))).toList.map fun d =>
    cyclePass p_fn he hf hu ha y₀ g d (m d) (hm d) (x_f d) ht hw hl hp1 hlog_t

theorem cycleBlock_length {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} {a : 𝓞 K}
    (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    (ha : Ideal.span {a} = v.asIdeal)
    (y₀ : ι) (g : Gal(K/ℚ))
    (m : Gal(K/ℚ) → P → 𝓞 K) (hm : ∀ d q l i, m d l = if p_fn q l i = y₀ then d • a else 1)
    {t w : ℝ} (x_f : Gal(K/ℚ) → ℝ) (ht : 0 < t)
    (hw : 0 < w) (hl : log v.resPrime.val ≤ w)
    (hp1 : 1 ≤ log v.resPrime.val)
    (hlog_t : log t + w + eps G ≤ G) :
    (cycleBlock p_fn he hf hu ha y₀ g m hm x_f ht hw hl hp1 hlog_t).length =
      Module.finrank ℚ K := by
  simp only [cycleBlock, List.length_map, Finset.length_toList, Finset.card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

theorem cycleBlock_playFactor {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} {a : 𝓞 K}
    (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    (ha : Ideal.span {a} = v.asIdeal)
    (y₀ : ι) (g : Gal(K/ℚ))
    (m : Gal(K/ℚ) → P → 𝓞 K) (hm : ∀ d q l i, m d l = if p_fn q l i = y₀ then d • a else 1)
    {t w : ℝ} (x_f : Gal(K/ℚ) → ℝ) (ht : 0 < t)
    (hw : 0 < w) (hl : log v.resPrime.val ≤ w)
    (hp1 : 1 ≤ log v.resPrime.val)
    (hlog_t : log t + w + eps G ≤ G) (j : ι) :
    playFactor (cycleBlock p_fn he hf hu ha y₀ g m hm x_f ht hw hl hp1 hlog_t) j =
      if j = y₀ then (Algebra.norm ℤ a : 𝓞 K) else 1 := by
  have hprod : ∀ l : List (Gal(K/ℚ)),
      playFactor (l.map fun d =>
        cyclePass p_fn he hf hu ha y₀ g d (m d) (hm d) (x_f d) ht hw hl hp1 hlog_t) j =
      (l.map fun d => if j = y₀ then d • a else (1 : 𝓞 K)).prod := by
    intro l
    induction l with
    | nil => simp [playFactor]
    | cons d l ih =>
      simp only [List.map_cons, playFactor_cons, ih, List.prod_cons]
      change (List.map (fun d => if j = y₀ then d • a else (1 : 𝓞 K)) l).prod *
        (cycleStepAt he hf ha y₀ g d j).factor = _
      rw [cycleStepAt_factor, mul_comm]
  rw [cycleBlock, hprod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  change ∏ d : Gal(K/ℚ), (if j = y₀ then d • a else (1 : 𝓞 K)) = _
  by_cases hj : j = y₀
  · simp [hj, norm_product a]
  · simp [hj]

theorem cycleBlock_int {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} {a : 𝓞 K}
    (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    (ha : Ideal.span {a} = v.asIdeal)
    (y₀ : ι) (g : Gal(K/ℚ))
    (m : Gal(K/ℚ) → P → 𝓞 K) (hm : ∀ d q l i, m d l = if p_fn q l i = y₀ then d • a else 1)
    {t w : ℝ} (x_f : Gal(K/ℚ) → ℝ) (ht : 0 < t)
    (hw : 0 < w) (hl : log v.resPrime.val ≤ w)
    (hp1 : 1 ≤ log v.resPrime.val)
    (hlog_t : log t + w + eps G ≤ G) (j : ι) :
    ∃ z : ℤ, 1 ≤ z.natAbs ∧ (z.natAbs = if j = y₀ then v.resPrime.val else 1) ∧
      playFactor (cycleBlock p_fn he hf hu ha y₀ g m hm x_f ht hw hl hp1 hlog_t) j = (z : 𝓞 K) := by
  rw [cycleBlock_playFactor]
  by_cases hj : j = y₀
  · refine ⟨Algebra.norm ℤ a, ?_, ?_, by simp [hj]⟩
    · rw [generator_norm ha hf]
      exact v.resPrime.property.pos
    · simp [hj, generator_norm ha hf]
  · exact ⟨1, le_rfl, by simp [hj], by simp [hj]⟩

theorem cycleBlock_err_le {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype ι] {S : ι → Sector} {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} {a : 𝓞 K}
    (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    (ha : Ideal.span {a} = v.asIdeal)
    (y₀ : ι) (g : Gal(K/ℚ))
    (m : Gal(K/ℚ) → P → 𝓞 K) (hm : ∀ d q l i, m d l = if p_fn q l i = y₀ then d • a else 1)
    {t w : ℝ} (x_f : Gal(K/ℚ) → ℝ) (ht : 0 < t)
    (hw : 0 < w) (hl : log v.resPrime.val ≤ w)
    (hp1 : 1 ≤ log v.resPrime.val)
    (hlog_t : log t + w + eps G ≤ G)
    {C : ℝ} (hC : 0 ≤ C)
    (ha_bd : ∀ σ : K →+* ℂ, ‖σ (a : K)‖ ≤ exp (log v.resPrime.val / Module.finrank ℚ K + C))
    (j : ι) (τ : K →+* ℂ)
    (u : Tape K ι S t)
    (x : (Output.play u (cycleBlock p_fn he hf hu ha y₀ g m hm x_f ht hw hl hp1 hlog_t)).X) :
    ‖τ ((playErr u (cycleBlock p_fn he hf hu ha y₀ g m hm x_f ht hw hl hp1 hlog_t) j x : 𝓞 K) : K)‖ ≤
      (Module.finrank ℚ K : ℝ) * exp ((Module.finrank ℚ K : ℝ) * C) *
        (v.resPrime.val : ℝ) ^ 2 * basisSum K τ := by
  let B := cycleBlock p_fn he hf hu ha y₀ g m hm x_f ht hw hl hp1 hlog_t
  let deg := Module.finrank ℚ K
  have hdeg_pos : (0 : ℕ) < deg := Module.finrank_pos
  let M : ℝ := exp (log v.resPrime.val / deg + C)
  have hM : 1 ≤ M := by
    refine Real.one_le_exp ?_
    have hp : (0 : ℝ) ≤ log v.resPrime.val :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_lt.le)
    positivity
  have hp_pos : (0 : ℝ) < v.resPrime.val := Nat.cast_pos.mpr v.resPrime.property.pos
  have hfac : ∀ u_p ∈ B, ‖τ (((u_p.s j).factor : 𝓞 K) : K)‖ ≤ M := by
    intro u_p hu_p
    dsimp only [B, cycleBlock] at hu_p
    rw [List.mem_map] at hu_p
    obtain ⟨d, _, rfl⟩ := hu_p
    change ‖τ (((cycleStepAt he hf ha y₀ g d j).factor : 𝓞 K) : K)‖ ≤ M
    rw [cycleStepAt_factor]
    by_cases hj : j = y₀
    · simp only [hj, ite_true]
      exact ha_bd (τ.comp (d : K →+* K))
    · simp only [hj, ite_false, map_one, norm_one]
      exact hM
  have hp_le : ∀ u_p ∈ B, (u_p.v.resPrime.val : ℝ) ≤ v.resPrime.val := by
    intro u_p hu_p
    dsimp only [B, cycleBlock] at hu_p
    rw [List.mem_map] at hu_p
    obtain ⟨d, _, rfl⟩ := hu_p
    change (((g * d) • v).resPrime.val : ℝ) ≤ _
    simp
  have herr := playErr_list_norm_le u B j x τ hM hp_pos.le hfac hp_le
  have hlen : B.length = deg := cycleBlock_length ..
  have hpow : M ^ deg = (v.resPrime.val : ℝ) * exp ((deg : ℝ) * C) := by
    unfold M
    rw [← exp_nat_mul]
    have hdeg_ne : (deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
    have hexp_eq : (deg : ℝ) * (log v.resPrime.val / deg + C) =
        log v.resPrime.val + (deg : ℝ) * C := by
      field_simp [hdeg_ne]
    rw [hexp_eq, exp_add, exp_log hp_pos]
  rw [hlen, hpow] at herr
  refine herr.trans_eq ?_
  ring

def completionPass {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    {y t : ℝ} {N : (j : ι) → Gal(K/ℚ) → ℕ}
    (D : (j : ι) → (i : Gal(K/ℚ)) → Fin (N j i) → Band)
    (cover : ∀ j i, ∀ r : ℝ, 0 < r → ∃ (k : Fin (N j i)) (m : ℤ),
      (v.resPrime.val : ℝ) ^ m * r ∈ padded G (D j i k))
    (ht : 0 < t) (hs : log t + eps G ≤ (G : ℝ) / 2) (hp : 1 ≤ log v.resPrime.val)
    (high : ∀ j i k, log (D j i k).hi ≤ y + (G : ℝ) / 2) :
    Pass K ι p_fn t :=
  (phasePass (p := p_fn) (fun _ => fullStep he hf (Equiv.refl _)) he hf hu
    (fun _ => (v.resPrime.val : 𝓞 K)) (fun _ _ _ => rfl)
    D cover ht hs hp high).splice G D (fun _ _ _ => rfl) ht.le

theorem completionPass_playFactor {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    {y t : ℝ} {N : (j : ι) → Gal(K/ℚ) → ℕ}
    (D : (j : ι) → (i : Gal(K/ℚ)) → Fin (N j i) → Band)
    (cover : ∀ j i, ∀ r : ℝ, 0 < r → ∃ (k : Fin (N j i)) (m : ℤ),
      (v.resPrime.val : ℝ) ^ m * r ∈ padded G (D j i k))
    (ht : 0 < t) (hs : log t + eps G ≤ (G : ℝ) / 2) (hp : 1 ≤ log v.resPrime.val)
    (high : ∀ j i k, log (D j i k).hi ≤ y + (G : ℝ) / 2) (j : ι) :
    playFactor [completionPass p_fn he hf hu D cover ht hs hp high] j =
      ((v.resPrime.val : ℤ) : 𝓞 K) := by
  change 1 * (fullStep he hf (Equiv.refl _)).factor = _
  rw [one_mul]
  change (v.resPrime.val : 𝓞 K) = _
  simp

theorem completionPass_int {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    {y t : ℝ} {N : (j : ι) → Gal(K/ℚ) → ℕ}
    (D : (j : ι) → (i : Gal(K/ℚ)) → Fin (N j i) → Band)
    (cover : ∀ j i, ∀ r : ℝ, 0 < r → ∃ (k : Fin (N j i)) (m : ℤ),
      (v.resPrime.val : ℝ) ^ m * r ∈ padded G (D j i k))
    (ht : 0 < t) (hs : log t + eps G ≤ (G : ℝ) / 2) (hp : 1 ≤ log v.resPrime.val)
    (high : ∀ j i k, log (D j i k).hi ≤ y + (G : ℝ) / 2) (j : ι) :
    ∃ z : ℤ, 1 ≤ z.natAbs ∧ z.natAbs = v.resPrime.val ∧
      playFactor [completionPass p_fn he hf hu D cover ht hs hp high] j = (z : 𝓞 K) :=
  ⟨(v.resPrime.val : ℤ), v.resPrime.property.pos, Int.natAbs_natCast _,
    completionPass_playFactor p_fn he hf hu D cover ht hs hp high j⟩

theorem completionPass_err_le {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype ι] {S : ι → Sector} {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    {y t : ℝ} {N : (j : ι) → Gal(K/ℚ) → ℕ}
    (D : (j : ι) → (i : Gal(K/ℚ)) → Fin (N j i) → Band)
    (cover : ∀ j i, ∀ r : ℝ, 0 < r → ∃ (k : Fin (N j i)) (m : ℤ),
      (v.resPrime.val : ℝ) ^ m * r ∈ padded G (D j i k))
    (ht : 0 < t) (hs : log t + eps G ≤ (G : ℝ) / 2) (hp : 1 ≤ log v.resPrime.val)
    (high : ∀ j i k, log (D j i k).hi ≤ y + (G : ℝ) / 2)
    (j : ι) (τ : K →+* ℂ) (u : Tape K ι S t)
    (x₀ : (Output.play u [completionPass p_fn he hf hu D cover ht hs hp high]).X) :
    ‖τ ((playErr u [completionPass p_fn he hf hu D cover ht hs hp high] j x₀ : 𝓞 K) : K)‖ ≤
      (v.resPrime.val : ℝ) * basisSum K τ :=
  playErr_single_norm_le u _ j x₀ τ

theorem completionPass_fits {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    {y t : ℝ} {N : (j : ι) → Gal(K/ℚ) → ℕ}
    (D : (j : ι) → (i : Gal(K/ℚ)) → Fin (N j i) → Band)
    (cover : ∀ j i, ∀ r : ℝ, 0 < r → ∃ (k : Fin (N j i)) (m : ℤ),
      (v.resPrime.val : ℝ) ^ m * r ∈ padded G (D j i k))
    (ht : 0 < t) (hs : log t + eps G ≤ (G : ℝ) / 2) (hp : 1 ≤ log v.resPrime.val)
    (high : ∀ j i k, log (D j i k).hi ≤ y + (G : ℝ) / 2)
    (hbudget : ∀ j i, (∑ k, (padded G (D j i k)).len) ≤ log v.resPrime.val + (N j i : ℝ) * (3 * eps G)) :
    FitsPeriod (completionPass p_fn he hf hu D cover ht hs hp high).s
      (completionPass p_fn he hf hu D cover ht hs hp high).tiles (eps G) :=
  phasePass_fits (p := p_fn) (fun _ => fullStep he hf (Equiv.refl _))
    he hf hu (fun _ => (v.resPrime.val : 𝓞 K)) (fun _ _ _ => rfl)
    D cover ht hs hp high hbudget

theorem completionPass_hi {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    {y t : ℝ} {N : (j : ι) → Gal(K/ℚ) → ℕ}
    (D : (j : ι) → (i : Gal(K/ℚ)) → Fin (N j i) → Band)
    (cover : ∀ j i, ∀ r : ℝ, 0 < r → ∃ (k : Fin (N j i)) (m : ℤ),
      (v.resPrime.val : ℝ) ^ m * r ∈ padded G (D j i k))
    (ht : 0 < t) (hs : log t + eps G ≤ (G : ℝ) / 2) (hp : 1 ≤ log v.resPrime.val)
    (high : ∀ j i k, log (D j i k).hi ≤ y + (G : ℝ) / 2) :
    log (completionPass p_fn he hf hu D cover ht hs hp high).κ = y + G :=
  phasePass_high (p := p_fn) (fun _ => fullStep he hf (Equiv.refl _))
    he hf hu (fun _ => (v.resPrime.val : 𝓞 K)) (fun _ _ _ => rfl)
    D cover ht hs hp high

theorem completionPass_lo {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    {x y t : ℝ} {N : (j : ι) → Gal(K/ℚ) → ℕ}
    (D : (j : ι) → (i : Gal(K/ℚ)) → Fin (N j i) → Band)
    (cover : ∀ j i, ∀ r : ℝ, 0 < r → ∃ (k : Fin (N j i)) (m : ℤ),
      (v.resPrime.val : ℝ) ^ m * r ∈ padded G (D j i k))
    (ht : 0 < t) (hs : log t + eps G ≤ (G : ℝ) / 2) (hp : 1 ≤ log v.resPrime.val)
    (high : ∀ j i k, log (D j i k).hi ≤ y + (G : ℝ) / 2)
    (hlo : ∀ j i k, x - (G : ℝ) / 2 + eps G ≤ log (D j i k).lo) :
    ∀ j i k, x - (G : ℝ) / 2 ≤
      log ((completionPass p_fn he hf hu D cover ht hs hp high).tiles.B j i k).lo :=
  phasePass_low (p := p_fn) (fun _ => fullStep he hf (Equiv.refl _))
    he hf hu (fun _ => (v.resPrime.val : 𝓞 K)) (fun _ _ _ => rfl)
    D cover ht hs hp high hlo

theorem completionPass_offer {K ι Q P : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {n G : ℕ} (p_fn : Q → P → Fin n → ι)
    {v : FinPlace K} (he : v.e = 1) (hf : v.f = 1) (hu : v.abv (discr K) = 1)
    {y t : ℝ} {N : (j : ι) → Gal(K/ℚ) → ℕ}
    (D : (j : ι) → (i : Gal(K/ℚ)) → Fin (N j i) → Band)
    (cover : ∀ j i, ∀ r : ℝ, 0 < r → ∃ (k : Fin (N j i)) (m : ℤ),
      (v.resPrime.val : ℝ) ^ m * r ∈ padded G (D j i k))
    (ht : 0 < t) (hs : log t + eps G ≤ (G : ℝ) / 2) (hp : 1 ≤ log v.resPrime.val)
    (high : ∀ j i k, log (D j i k).hi ≤ y + (G : ℝ) / 2)
    (j : ι) (i : Gal(K/ℚ)) (k : Fin (N j i)) (z : Fin 3) :
    (completionPass p_fn he hf hu D cover ht hs hp high).offers j i (slice3 G (D j i k) z) :=
  phasePass_offer (p := p_fn) (fun _ => fullStep he hf (Equiv.refl _))
    he hf hu (fun _ => (v.resPrime.val : 𝓞 K)) (fun _ _ _ => rfl)
    D cover ht hs hp high j i k z

end CycleAndCompletion

/-! ## Section 4: Extras Timing, `Windows`, `Tape.includes`, and `PaidPlay` -/

section ScheduleHelpers

theorem t_ext_of_hits {α : Type} {P δ t₀ : ℝ} (hP : 0 < P)
    (h₀ : Hits P δ t₀) (req : α → ℝ) :
    ∃ t : α → ℝ, (∀ r, Hits P δ (t r - req r)) ∧ (∀ r, t₀ - P ≤ t r ∧ t r ≤ t₀) := by
  refine ⟨fun r => t₀ + req r - (Int.ceil (req r / P) : ℝ) * P, ?_, ?_⟩
  · intro r
    obtain ⟨m₀, hm₀⟩ := h₀
    refine ⟨m₀ - Int.ceil (req r / P), ?_⟩
    have hsub : (t₀ + req r - (Int.ceil (req r / P) : ℝ) * P - req r) -
        ((m₀ - Int.ceil (req r / P) : ℤ) : ℝ) * P = t₀ - (m₀ : ℝ) * P := by
      push_cast
      ring
    rw [hsub]
    exact hm₀
  · intro r
    have hlo : (req r / P : ℝ) ≤ Int.ceil (req r / P) := Int.le_ceil _
    have hhi : (Int.ceil (req r / P) : ℝ) < req r / P + 1 := Int.ceil_lt_add_one _
    have hmul_lo : req r ≤ (Int.ceil (req r / P) : ℝ) * P := by
      simpa only [div_mul_cancel₀ _ hP.ne'] using (mul_le_mul_of_nonneg_right hlo hP.le)
    have hmul_hi : (Int.ceil (req r / P) : ℝ) * P < req r + P := by
      have h := mul_lt_mul_of_pos_right hhi hP
      rw [add_mul, one_mul, div_mul_cancel₀ _ hP.ne'] at h
      exact h
    exact ⟨by linarith only [hmul_hi], by linarith only [hmul_lo]⟩

theorem windows_of_pos {K σ ι₀ P : Type} [Field K] [NumberField K] [Fintype ι₀]
    {G n b N_pos : ℕ} {S₀ : ι₀ → Sector} {t_top : ℝ} {p₀ : PUnit.{1} → P → Fin b → ι₀}
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (hzero : ∀ q, IsEmpty (init₀ q).U)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (x_pos : Fin N_pos → ℝ)
    (hG : (log G) ^ 2 ≤ (G : ℝ) / 2)
    (hgap : ∀ i j : Fin N_pos, i < j → x_pos i + 8 * (G : ℝ) ≤ x_pos j)
    (pos_lo pos_hi : Fin G → σ → Fin n → Pass K ι₀ p₀ t_top → Fin N_pos)
    (ho : ∀ r z i, (passes r z i).Pairwise fun u v => pos_hi r z i v < pos_lo r z i u)
    (hcross : ∀ r s : Fin G, r < s → ∀ z w i j,
      ∀ u ∈ passes r z i, ∀ v ∈ passes s w j, pos_hi s w j v < pos_lo r z i u)
    (hlo : ∀ r z i, ∀ u ∈ passes r z i, ∀ j i' k,
      x_pos (pos_lo r z i u) - 3 * (G : ℝ) / 4 ≤ log (u.tiles.B j i' k).lo)
    (hhi : ∀ r z i, ∀ u ∈ passes r z i,
      log u.κ ≤ x_pos (pos_hi r z i u) + G)
    (hper : ∀ r z i, ∀ u ∈ passes r z i, FitsPeriod u.s u.tiles (eps G))
    (a : Erdos137.Calibration.Edge.History G σ) (q : Fin G → Fin n) :
    Windows (init₀ q) (coordSeq passes a q) G := by
  have hstep : ∀ r s z w (u v : Pass K ι₀ p₀ t_top),
      u ∈ passes r z (q r) → v ∈ passes s w (q s) →
      pos_hi s w (q s) v < pos_lo r z (q r) u →
      ∀ j i' k, v.κ ≤ eps G * (u.tiles.B j i' k).lo := by
    intro r s z w u v hu hv hlt j i' k
    have hpos := (u.tiles.B j i' k).pos
    rw [← log_le_log_iff v.pos (mul_pos (eps_pos G) hpos),
      log_mul (eps_pos G).ne' hpos.ne', eps, log_exp]
    have hg := hgap _ _ hlt
    have h1 := hlo r z (q r) u hu j i' k
    have h2 := hhi s w (q s) v hv
    have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    linarith only [hG, hg, h1, h2, hG0]
  refine ⟨fun _ _ i => ((hzero q).false i).elim, ?_, ?_⟩
  · unfold Output.ordered coordSeq
    refine run_pairwise (fun r z => passes r z (q r)) a
      (fun u v => ∀ j i' k, v.κ ≤ eps G * (u.tiles.B j i' k).lo) ?_ ?_ G
    · intro r z
      exact map_pairs _ (ho r z (q r)) fun u hu v hv hlt => hstep r r z z u v hu hv hlt
    · intro r s hrs z w u hu v hv
      exact hstep r s z w u v hu hv (hcross r s hrs z w (q r) (q s) u hu v hv)
  · intro u hu
    obtain ⟨r, z, _, _, hmem⟩ := run_member (fun r z => passes r z (q r)) a G u hu
    exact hper r z (q r) u hmem

theorem tape_includes_of_fresh {K σ ι₀ P : Type} [Field K] [NumberField K] [Fintype ι₀]
    {G n b : ℕ} {S₀ : ι₀ → Sector} {t_top : ℝ} {p₀ : PUnit.{1} → P → Fin b → ι₀}
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (hist : Erdos137.Calibration.Edge.History G σ) (q : Fin G → Fin n)
    {r : Fin G} {z : σ} (hhist : hist r = some z)
    {a₀ : Pass K ι₀ p₀ t_top} (ha₀ : a₀ ∈ passes r z (q r))
    {j : ι₀} {g : Gal(K/ℚ)} {B : Band}
    (hoff : ∀ k : Fin 3, a₀.offers j g (slice3 G B k)) :
    (coordTape init₀ passes hist q).includes j g B (Calendar.pad G) := by
  intro D hD
  obtain ⟨k, hk⟩ := (slice3_all G B D).mpr hD
  subst hk
  have hin : a₀ ∈ coordSeq passes hist q :=
    in_run (fun i s => passes i s (q i)) hist r z hhist a₀ ha₀ G r.isLt
  exact Tape.fresh (init₀ q) (coordSeq passes hist q) a₀ hin (hoff k)

theorem coordTape_paid_leaves_ub {K σ ι₀ P : Type} [Field K] [NumberField K] [Fintype ι₀]
    {G n b : ℕ} {S₀ : ι₀ → Sector} {t_top : ℝ} {p₀ : PUnit.{1} → P → Fin b → ι₀}
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (hist : Erdos137.Calibration.Edge.History G σ) (q : Fin G → Fin n)
    (hzero : IsEmpty (init₀ q).U)
    {v₀ : FinPlace K} {κ₀ : ℝ} (M : ScaledModel v₀ κ₀) {h_top R : ℝ}
    (hh : 0 ≤ h_top)
    (hinit : ((init₀ q).leaves M h_top).UB ⊥ (Asymptotic.const M.U (h_top * R))) :
    ((coordTape init₀ passes hist q).leaves M h_top).UB ⊥
      (Asymptotic.const M.U (h_top * (R + (coordTape init₀ passes hist q).length))) := by
  have hlen0 : (init₀ q).length = 0 := by
    unfold Tape.length
    have : IsEmpty (init₀ q).U := hzero
    simp
  have hinit' : ((init₀ q).leaves M h_top).UB ⊥
      (Asymptotic.const M.U (h_top * (R + (init₀ q).length))) := by
    rwa [hlen0, add_zero]
  exact (init₀ q).paid_play M (coordSeq passes hist q) hh hinit'

end ScheduleHelpers

end
end Erdos137.FinalPlan

#print axioms Erdos137.FinalPlan.play_affine
#print axioms Erdos137.FinalPlan.play_blocks_factor_int
#print axioms Erdos137.FinalPlan.play_blocks_norm_le
#print axioms Erdos137.FinalPlan.detTapeFleet_out_norm_le
#print axioms Erdos137.FinalPlan.cycleBlock_int
#print axioms Erdos137.FinalPlan.cycleBlock_err_le
#print axioms Erdos137.FinalPlan.completionPass_int
#print axioms Erdos137.FinalPlan.completionPass_err_le
#print axioms Erdos137.FinalPlan.t_ext_of_hits
#print axioms Erdos137.FinalPlan.windows_of_pos
#print axioms Erdos137.FinalPlan.tape_includes_of_fresh
#print axioms Erdos137.FinalPlan.coordTape_paid_leaves_ub
