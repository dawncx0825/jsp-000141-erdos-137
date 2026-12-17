import UpChebMetricChoice
import UpChebMetricDiscount
import UpChebSweepMarked

namespace Erdos137.FinalStage

open NumberField Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus WindowPrice Profile
open Erdos137.Relative Erdos137.Up Erdos137.Up.Calendar
open Erdos137.Price Erdos137.Price.D5
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Calibration
open Erdos137.Calibration.Edge
open scoped Classical BigOperators

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

section WarmHelpers

theorem local_pi_eval {ι : Type} [Finite ι] {X : ι → Type} {A : ∀ i, Env (X i)} (s : ι) :
    (Env.pi A).Local (A s) (fun x => x s) :=
  fun _ _ _ h => (Env.pi_rel.mp h) s

theorem local_prod_fst {X₁ X₂ Y₁ : Type} {A₁ : Env X₁} {A₂ : Env X₂} {B₁ : Env Y₁}
    {f : Y₁ → X₁} (hf : B₁.Local A₁ f) :
    (B₁.prod A₂).Local (A₁.prod A₂) (fun xy => (f xy.1, xy.2)) :=
  fun _ _ _ h => ⟨hf h.1, h.2⟩

theorem warmUB_pull_pi_eval {E : Type} [Field E] [NumberField E]
    {ι : Type} [Finite ι] {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} (s : ι) {v : FinPlace E} {κ c : ℝ} {T U : Test E (A s)}
    (h : WarmUB v κ T U c) :
    WarmUB v κ (T.pull (local_pi_eval s)) (U.pull (local_pi_eval s)) c :=
  h.pull (local_pi_eval s)

theorem cost_pull_pi_eval {E : Type} [Field E] [NumberField E] [Profiles]
    {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} (W : WindowPrice.System E) (s : ι) (t : Test E (A s)) :
    W.C.cost (t.pull (local_pi_eval s)) = W.C.cost t := by
  let f : ∀ i, Test E (A i) := fun i => if h : i = s then h ▸ t else 0
  have hpi := W.C_transfer.cost_pi (A := A) f
  have hlhs : (∑ i, (f i).pull (show (Env.pi A).Local (A i) (fun x => x i) from
      fun _ _ _ r => (Env.pi_rel.mp r) i)) = t.pull (local_pi_eval s) := by
    rw [Finset.sum_eq_single s]
    · simp [f]
    · intro i _ hi
      simp [f, hi]
    · intro hs; exact (hs (mem_univ s)).elim
  have hrhs : (∑ i, W.C.cost (f i)) = W.C.cost t := by
    rw [Finset.sum_eq_single s]
    · simp [f]
    · intro i _ hi
      simp [f, hi, W.C_transfer.cost_zero]
    · intro hs; exact (hs (mem_univ s)).elim
  rw [hlhs, hrhs] at hpi
  exact hpi

theorem pull_comp_eq {E X₀ X₁ X₂ : Type} [Field E]
    {A₀ : Env X₀} {A₁ : Env X₁} {A₂ : Env X₂}
    {f : X₁ → X₀} {g : X₂ → X₁} (hf : A₁.Local A₀ f) (hg : A₂.Local A₁ g)
    (T : Test E A₀) : T.pull (hf.comp hg) = (T.pull hf).pull hg := by
  induction T using Test.induct2 with
  | zero => simp
  | tap t h => simp only [Test.tap, Test.pull_run]; rfl
  | win w d h => simp only [Test.win, Test.pull_run]; rfl
  | add t u it iu => simp only [map_add, it, iu]

theorem pull_id_eq {E X : Type} [Field E] {A : Env X} (T : Test E A) :
    T.pull (Env.local_id (A := A)) = T := by
  induction T using Test.induct2 with
  | zero => simp
  | tap t h => simp only [Test.tap, Test.pull_run]; rfl
  | win w d h => simp only [Test.win, Test.pull_run]; rfl
  | add t u it iu => simp only [map_add, it, iu]

theorem cost_pull_pi_prod {E : Type} [Field E] [NumberField E] [Profiles]
    {ι : Type} [Finite ι] {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
    (W : WindowPrice.System E) (s : ι) (t : Test E ((A s).prod B)) :
    W.C.cost (t.pull (local_prod_fst (A₂ := B) (local_pi_eval s))) = W.C.cost t := by
  let Rest := ∀ i : {i : ι // i ≠ s}, X i.1
  let B_rest : Env Rest := Env.pi (fun i => A i.1)
  let eqv : ((∀ i, X i) × Y) ≃ ((X s × Y) × Rest) :=
    { toFun := fun xy => ((xy.1 s, xy.2), fun i => xy.1 i.1)
      invFun := fun xy => (fun i => if h : i = s then h ▸ xy.1.1 else xy.2 ⟨i, h⟩, xy.1.2)
      left_inv := fun xy => by
        refine Prod.ext (funext fun j => ?_) rfl
        by_cases h : j = s
        · subst h; simp
        · simp [h]
      right_inv := fun xy => by
        refine Prod.ext (Prod.ext ?_ rfl) (funext fun j => ?_)
        · simp
        · simp [j.2] }
  have hiso : ((Env.pi A).prod B).IsIso (((A s).prod B).prod B_rest) eqv := by
    intro I p q
    constructor
    · intro h
      refine ⟨⟨(Env.pi_rel.mp h.1) s, h.2⟩, ?_⟩
      intro i
      exact (Env.pi_rel.mp h.1) i.1
    · intro h
      refine ⟨Env.pi_rel.mpr fun i => ?_, h.1.2⟩
      by_cases hi : i = s
      · subst hi; exact h.1.1
      · exact (Env.pi_rel.mp h.2) ⟨i, hi⟩
  have hpull : t.pull (local_prod_fst (A₂ := B) (local_pi_eval (A := A) s)) =
      (t.pull (Env.local_fst (A := (A s).prod B) (B := B_rest))).pull hiso.local := by
    exact pull_comp_eq (E := E) (Env.local_fst (A := (A s).prod B) (B := B_rest)) hiso.local t
  rw [hpull, W.C_transfer.cost_iso hiso]
  exact W.C_transfer.cost_fst t

theorem warmUB_mono_right {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
    {A : Env X} {v : FinPlace E} {κ c : ℝ} {T U₁ U₂ : Test E A}
    (h : WarmUB v κ T U₁ c) (hle : ∀ L : ScaledModel v κ, U₁.read L ≤ U₂.read L) :
    WarmUB v κ T U₂ c :=
  fun L => (h L).mono le_rfl (hle L)

theorem warmUB_mono_left {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
    {A : Env X} {v : FinPlace E} {κ c : ℝ} {T₁ T₂ U : Test E A}
    (h : WarmUB v κ T₂ U c) (hle : ∀ L : ScaledModel v κ, T₁.read L ≤ T₂.read L) :
    WarmUB v κ T₁ U c :=
  fun L => (h L).mono (hle L) le_rfl

theorem warmUB_refl {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
    {A : Env X} (v : FinPlace E) (κ : ℝ) (T : Test E A) :
    WarmUB v κ T T 0 := fun L => by
  rw [map_zero]
  exact Read.ub_refl _

theorem warmUB_of_read_le {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
    {A : Env X} {v : FinPlace E} {κ : ℝ} {T U : Test E A}
    (hle : ∀ L : ScaledModel v κ, T.read L ≤ U.read L) :
    WarmUB v κ T U 0 := fun L => by
  rw [map_zero]
  exact (Read.ub_refl _).mono (hle L) le_rfl

theorem warmUB_add_common_right {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
    {A : Env X} {v : FinPlace E} {κ c : ℝ} {T U : Test E A}
    (h : WarmUB v κ T U c) (V : Test E A) :
    WarmUB v κ (T + V) (U + V) c := by
  simpa only [add_comm V] using h.above V

theorem win_marker_read_mono {E Y : Type} [Field E] [NumberField E]
    [Finite Y] [Nonempty Y] {A : Env Y} {I : Sector} {x : Y → 𝓞 E} (hx : A.Typed I x)
    {D₁ D₂ : Band} (hD : D₁ ≤ D₂) {H : ℝ}
    {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws] :
    (Test.win (Win.marker I x hx) D₁ H).read L ≤
      (Test.win (Win.marker I x hx) D₂ H).read L := by
  refine Read.le_iff.mpr fun W y hy => ?_
  have ha := hy.assigns
  simp only [Test.read_win, Win.sees_read, ha, true_and,
    Win.slope_one (w := Win.marker I x hx) rfl, Band.lid_zero] at hy ⊢
  refine hy.mono (D₂.window_up 0 H).toRadial (D₁.window_up 0 H).toRadial fun r _ => ?_
  by_cases hr : r ∈ D₁
  · rw [D₁.up_of_mem 0 H hr, D₂.up_of_mem 0 H (hD hr)]
  · rw [D₁.up_of_notMem 0 H hr]
    by_cases hr2 : r ∈ D₂
    · rw [D₂.up_of_mem 0 H hr2]
      exact le_max_left _ _
    · rw [D₂.up_of_notMem 0 H hr2]

theorem le_withSide_self {E' X' Y' : Type} [Field E'] [NumberField E']
    [Finite X'] [Nonempty X'] [Finite Y'] [Nonempty Y']
    {A' : Env X'} {B' : Env Y'} (U' : Test E' B') (Q' : Test E' (A'.prod B')) (T' : Test E' A')
    {v : FinPlace E'} {κ : ℝ} (L : ScaledModel v κ) :
    Q'.read L ≤ (withSide U' Q' T').read L := by
  unfold withSide
  rw [Test.read_add, Test.read_add]
  exact le_sup_right.trans le_sup_right

theorem read_add_le {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
    {A : Env X} {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ)
    {T₁ T₂ U : Test E A} (h₁ : T₁.read L ≤ U.read L) (h₂ : T₂.read L ≤ U.read L) :
    (T₁ + T₂).read L ≤ U.read L := by
  rw [Test.read_add]
  exact sup_le h₁ h₂

theorem read_le_add_left {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
    {A : Env X} {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) (T₁ T₂ : Test E A) :
    T₁.read L ≤ (T₁ + T₂).read L := by
  rw [Test.read_add]; exact le_sup_left

theorem read_le_add_right {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
    {A : Env X} {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) (T₁ T₂ : Test E A) :
    T₂.read L ≤ (T₁ + T₂).read L := by
  rw [Test.read_add]; exact le_sup_right

theorem read_le_add_mono_left {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
    {A : Env X} {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ)
    {T U₁ U₂ : Test E A} (h : T.read L ≤ U₁.read L) :
    T.read L ≤ (U₁ + U₂).read L :=
  h.trans (read_le_add_left L U₁ U₂)

theorem read_le_add_mono_right {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
    {A : Env X} {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ)
    {T U₁ U₂ : Test E A} (h : T.read L ≤ U₂.read L) :
    T.read L ≤ (U₁ + U₂).read L :=
  h.trans (read_le_add_right L U₁ U₂)

end WarmHelpers

section AssemblyTransfer

variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
variable [IsGalois ℚ E] [IsTotallyComplex E] {M : ℕ} [NeZero M] {ζ : E}
  {hζ : IsPrimitiveRoot ζ M} {t : ℝ} {V U : I → Actual E} {fee : I → ℝ}
  {D : ∀ i, LeafData hζ t X Z (V i) (fee i)} {A : Arrangement hζ V U fee D}

omit [IsTotallyComplex E] in
theorem assembly_baseWindows_le_archive {N : ℕ} {P : WindowPrice.System E}
    (p : Assembly P A G N) {v : FinPlace E} (L : ScaledModel v 0) :
    (baseWindows hζ V U fee D A p.B p.B.H).read L ≤ (Track.archive p.tracks).read L := by
  unfold baseWindows leafPool
  rw [Test.read_sum]
  refine Finset.sup_le fun j _ => ?_
  rw [Test.read_sum]
  refine Finset.sup_le fun k _ => ?_
  unfold leafWindows
  rw [Test.read_sum]
  refine Finset.sup_le fun σ _ => ?_
  rw [Test.read_sum]
  refine Finset.sup_le fun l hl => ?_
  let nom : Nominal p.B hζ V U fee D A := ⟨j, k, σ, ⟨l, hl⟩⟩
  let i : ↥(p.oldᶜ) := p.labels.symm nom
  have hm := p.matched i
  have heq : p.labels i = nom := p.labels.apply_symm_apply nom
  rw [heq] at hm
  have hen := p.enlarged_band i.val i.property
  have hband_le : p.core i.val ≤ (p.tracks i.val).band := by
    rw [Band.le_iff]
    refine ⟨?_, ?_⟩
    · rw [hen.2.1]
      exact mul_le_of_le_one_left (p.core i.val).pos.le (Calendar.pad G).small.le
    · rw [hen.2.2]
      exact (le_div_iff₀ (Calendar.pad G).pos).mpr
        (mul_le_of_le_one_right (p.core i.val).hi_pos.le (Calendar.pad G).small.le)
  have hmem : (p.tracks i.val).old.read L ≤ (Track.archive p.tracks).read L := by
    rw [Track.archive, Test.read_sum]
    exact Finset.le_sup (f := fun i => (p.tracks i).old.read L) (mem_univ i.val)
  refine le_trans ?_ hmem
  have hmono := win_marker_read_mono
    (((p.B.C j).typed k).post (fun z => σ • z)) hband_le (H := p.B.H) L
  rcases hm with ⟨hht, hsec, hx', hband⟩
  change (p.tracks i.val).height = p.B.H at hht
  change (p.tracks i.val).sector = (p.B.C j).I k at hsec
  change (p.tracks i.val).x = (fun z => σ • z) ∘ (p.B.C j).signal k at hx'
  change p.core i.val = nominalBand p.B hζ V U fee D A j nom.2.2 at hband
  have h1 : Test.win (Win.marker ((p.B.C j).I k) ((fun z => σ • z) ∘ (p.B.C j).signal k)
      (((p.B.C j).typed k).post (fun z => σ • z))) (p.core i.val) p.B.H =
      (trim (p.tracks i.val) (p.core i.val)).old := by
    change Test.win _ _ _ = Test.win (Win.marker (p.tracks i.val).sector (p.tracks i.val).x
      (p.tracks i.val).typed) (p.core i.val) (p.tracks i.val).height
    rw [hht]
    congr 2
    · exact hsec.symm
    · exact hx'.symm
  have h2 : Test.win (Win.marker ((p.B.C j).I k) ((fun z => σ • z) ∘ (p.B.C j).signal k)
      (((p.B.C j).typed k).post (fun z => σ • z))) (p.tracks i.val).band p.B.H =
      (p.tracks i.val).old := by
    change Test.win _ _ _ = Test.win (Win.marker (p.tracks i.val).sector (p.tracks i.val).x
      (p.tracks i.val).typed) (p.tracks i.val).band (p.tracks i.val).height
    rw [hht]
    congr 2
    · exact hsec.symm
    · exact hx'.symm
  rw [h1, h2] at hmono
  have h3 : Test.win (Win.marker ((p.B.C j).I k) (fun y => σ • (p.B.C j).signal k y)
      (((p.B.C j).typed k).post (fun z => σ • z)))
      ((A.m.band l).scale (Up.factor j * p.B.κ) (mul_pos (factor_pos j) p.B.hk)) p.B.H =
      (trim (p.tracks i.val) (p.core i.val)).old := by
    rw [← h1]
    exact congrArg (fun d => Test.win (Win.marker ((p.B.C j).I k) ((fun z => σ • z) ∘ (p.B.C j).signal k)
      (((p.B.C j).typed k).post (fun z => σ • z))) d p.B.H) hband.symm
  rw [h3]
  exact hmono

omit [IsTotallyComplex E] in
theorem assembly_margin_compl_eq_edgeBill {N : ℕ} {P : WindowPrice.System E}
    (p : Assembly P A G N) :
    archivedCost p.tracks p.oldᶜ -
      archivedCost (fun i => trim (p.tracks i) (p.core i)) p.oldᶜ =
    edgeBill p.B hζ V U fee D A := by
  have he : ∀ i ∈ p.oldᶜ,
      (p.tracks i).sector.mass * (p.tracks i).height * (p.tracks i).band.len -
      (trim (p.tracks i) (p.core i)).sector.mass * (trim (p.tracks i) (p.core i)).height *
        (trim (p.tracks i) (p.core i)).band.len =
      (p.tracks i).sector.mass * (2 * eps G * p.B.H) := by
    intro i hi
    have hen := p.enlarged_band i hi
    have hm := margin_cost (p.tracks i) (p.core i) G hen
    have hht : (p.tracks i).height = p.B.H := by
      let j : ↥(p.oldᶜ) := ⟨i, hi⟩
      exact (p.matched j).1
    change (p.tracks i).sector.mass * (p.tracks i).height * (p.tracks i).band.len -
      (p.tracks i).sector.mass * (p.tracks i).height * (p.core i).len = _
    rw [← mul_sub, ← Erdos137.Price.margin, hm, hht]
  rw [archivedCost, archivedCost, ← Finset.sum_sub_distrib, Finset.sum_congr rfl he]
  rw [← Finset.sum_coe_sort p.oldᶜ]
  have hcomp : (∑ i : ↥(p.oldᶜ), (p.tracks i.val).sector.mass * (2 * eps G * p.B.H)) =
      ∑ nom : Nominal p.B hζ V U fee D A,
        (p.tracks (p.labels.symm nom).val).sector.mass * (2 * eps G * p.B.H) :=
    (Equiv.sum_comp p.labels.symm (fun i : ↥(p.oldᶜ) =>
      (p.tracks i.val).sector.mass * (2 * eps G * p.B.H))).symm
  rw [hcomp]
  have hnom : ∀ nom : Nominal p.B hζ V U fee D A,
      (p.tracks (p.labels.symm nom).val).sector.mass * (2 * eps G * p.B.H) =
        p.B.ω nom.1 * (2 * eps G * p.B.H) := by
    intro nom
    have hm := p.matched (p.labels.symm nom)
    rw [p.labels.apply_symm_apply] at hm
    change (trim (p.tracks (p.labels.symm nom).val) (p.core (p.labels.symm nom).val)).sector.mass *
        (2 * eps G * p.B.H) = _
    rw [hm.2.1, (p.B.C nom.1).mass]
  simp_rw [hnom]
  rw [Fintype.sum_sigma, edgeBill]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

def assemblySeedCleanBase {N : ℕ} {P : WindowPrice.System E} (p : Assembly P A G N) :
    Test E (loaded p.B p.F p.Y p.flatY).env :=
  auxiliary p.B p.F p.Y p.flatY +
    (show Test E (loaded p.B p.F p.Y p.flatY).env from
      ((Track.archive p.tracks).pull p.F.work.loc).pull p.Y.loc) +
    (show Test E (loaded p.B p.F p.Y p.flatY).env from
      rawPrefix p.B p.F p.Y N p.T)

def assemblySeedClean {N : ℕ} {P : WindowPrice.System E} (p : Assembly P A G N)
    (Q₁ : Test E p.signals.env) : Test E p.signals.env :=
  withSide p.U₁ Q₁ (assemblySeedCleanBase p)

theorem warmUB_seedCleanBase_to_stageLoad {N : ℕ} {P : WindowPrice.System E}
    (p : Assembly P A G N) :
    WarmUB P.v₀ 0 (assemblySeedCleanBase p)
      (((loaded p.B p.F p.Y p.flatY).scheduledPlan hζ V U fee D A
        (primaryAux p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T)).test)
      (edgeBill p.B hζ V U fee D A) := by
  have htr := trim_recovers p.B p.F p.Y p.flatY hζ V U fee D A P 0 p.tracks p.old p.core
    p.enlarged_band (fun i hi => matches_inside p.B hζ V U fee D A (p.matched ⟨i, hi⟩))
  rw [assembly_margin_compl_eq_edgeBill p] at htr
  have h1 := warmUB_add_common_right (htr.above (auxiliary p.B p.F p.Y p.flatY))
    (show Test E (loaded p.B p.F p.Y p.flatY).env from rawPrefix p.B p.F p.Y N p.T)
  refine warmUB_mono_right h1 fun L => ?_
  rw [test_edges]
  change (auxiliary p.B p.F p.Y p.flatY +
      ((show Test E (loaded p.B p.F p.Y p.flatY).env from
          priorTail p.B p.F p.Y p.flatY 0 p.tracks p.old) +
        baseWindows hζ V U fee D A (loaded p.B p.F p.Y p.flatY) p.B.H) +
      (show Test E (loaded p.B p.F p.Y p.flatY).env from
        rawPrefix p.B p.F p.Y N p.T)).read L ≤
    (primaryAux p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T +
      edges (loaded p.B p.F p.Y p.flatY) hζ V U fee D A +
      baseWindows hζ V U fee D A (loaded p.B p.F p.Y p.flatY) (loaded p.B p.F p.Y p.flatY).H).read L
  have hH : (loaded p.B p.F p.Y p.flatY).H = p.B.H := rfl
  have hpri : primaryAux p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T =
      (auxiliary p.B p.F p.Y p.flatY +
        (show Test E (loaded p.B p.F p.Y p.flatY).env from
          priorTail p.B p.F p.Y p.flatY 0 p.tracks p.old)) +
        (show Test E (loaded p.B p.F p.Y p.flatY).env from
          rawPrefix p.B p.F p.Y N p.T) := rfl
  rw [hH, hpri]
  refine read_add_le L (read_add_le L ?_ (read_add_le L ?_ ?_)) ?_
  · apply read_le_add_mono_left L; apply read_le_add_mono_left L; apply read_le_add_mono_left L
    exact read_le_add_left L _ _
  · apply read_le_add_mono_left L; apply read_le_add_mono_left L; apply read_le_add_mono_left L
    exact read_le_add_right L _ _
  · exact read_le_add_right L _ _
  · apply read_le_add_mono_left L; apply read_le_add_mono_left L
    exact read_le_add_right L _ _

theorem warmUB_stageLoad_to_seedCleanBase {N : ℕ} {P : WindowPrice.System E}
    (p : Assembly P A G N) :
    WarmUB P.v₀ 0
      (((loaded p.B p.F p.Y p.flatY).scheduledPlan hζ V U fee D A
        (primaryAux p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T)).test)
      (assemblySeedCleanBase p)
      (edgeBill p.B hζ V U fee D A) := by
  let S_env := loaded p.B p.F p.Y p.flatY
  have he : WarmUB P.v₀ 0 (edges S_env hζ V U fee D A) (0 : Test E S_env.env)
      (edgeBill p.B hζ V U fee D A) :=
    cold_edges S_env hζ V U fee D A P.v₀ p.hb
  have hsub : WarmUB P.v₀ 0 (archived p.tracks p.old) (Track.archive p.tracks) 0 :=
    warmUB_of_read_le fun L => by
      rw [← archived_add p.tracks p.old, Test.read_add]
      exact le_sup_left
  let arch : Test E S_env.env := ((Track.archive p.tracks).pull p.F.work.loc).pull p.Y.loc
  have hp : WarmUB P.v₀ 0 (show Test E S_env.env from priorTail p.B p.F p.Y p.flatY 0 p.tracks p.old)
      arch 0 := by
    have hpull : WarmUB P.v₀ 0
        (show Test E S_env.env from ((archived p.tracks p.old).pull p.F.work.loc).pull p.Y.loc)
        arch 0 :=
      (hsub.pull p.F.work.loc).pull p.Y.loc
    intro L
    have hL := hpull L
    have hr : (show Test E S_env.env from priorTail p.B p.F p.Y p.flatY 0 p.tracks p.old).read L =
        (show Test E S_env.env from ((archived p.tracks p.old).pull p.F.work.loc).pull p.Y.loc).read L := by
      unfold priorTail
      change (_ + (0 : Test E S_env.env)).read L = _
      rw [Test.read_add, Test.read_zero, sup_bot_eq]
    rw [hr]
    exact hL
  have hbase_le : WarmUB P.v₀ 0 (baseWindows hζ V U fee D A p.B p.B.H)
      (Track.archive p.tracks) 0 :=
    warmUB_of_read_le fun L => assembly_baseWindows_le_archive p L
  have hw : WarmUB P.v₀ 0 (baseWindows hζ V U fee D A S_env p.B.H) arch 0 := by
    rw [← loaded_windows p.B p.F p.Y p.flatY hζ V U fee D A]
    exact (hbase_le.pull p.F.work.loc).pull p.Y.loc
  have hw0 : WarmUB P.v₀ 0 (edges S_env hζ V U fee D A + baseWindows hζ V U fee D A S_env p.B.H)
      arch (edgeBill p.B hζ V U fee D A) := by
    have hsum := he.add hw
    rw [add_zero, zero_add] at hsum
    exact hsum
  have hcomb := ((hp.above (auxiliary p.B p.F p.Y p.flatY)).add
    (warmUB_refl P.v₀ 0 (show Test E S_env.env from rawPrefix p.B p.F p.Y N p.T))).add hw0
  rw [zero_add, zero_add] at hcomb
  refine warmUB_mono_left (warmUB_mono_right hcomb fun L => ?_) fun L => ?_
  · change ((auxiliary p.B p.F p.Y p.flatY + arch +
      (show Test E S_env.env from rawPrefix p.B p.F p.Y N p.T)) + arch).read L ≤
      (assemblySeedCleanBase p).read L
    unfold assemblySeedCleanBase
    refine read_add_le L (read_add_le L (read_add_le L ?_ ?_) ?_) ?_
    · exact (read_le_add_left L _ _).trans (read_le_add_left L _ _)
    · exact (read_le_add_right L _ _).trans (read_le_add_left L _ _)
    · exact read_le_add_right L _ _
    · exact (read_le_add_right L _ _).trans (read_le_add_left L _ _)
  · rw [test_edges]
    have hH : S_env.H = p.B.H := rfl
    have hpri : primaryAux p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T =
        (auxiliary p.B p.F p.Y p.flatY +
          (show Test E S_env.env from priorTail p.B p.F p.Y p.flatY 0 p.tracks p.old)) +
          (show Test E S_env.env from rawPrefix p.B p.F p.Y N p.T) := rfl
    rw [hH, hpri]
    simp only [Test.read_add]
    exact le_of_eq (by ac_rfl)

end AssemblyTransfer

section StageRunTransfer

variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
  {A : Arrangement hζ V U fee D}
  {o : Option (Whole m k) → ℕ} {P : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}

local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2*N) (Whole m k)
local notation "rk" => Fintype.card (Γ)

def seedCleanRun (u : StageRun P A o Z G N s top R) : Test E u.p.signals.env :=
  assemblySeedClean u.p (basal (boardValues_typed u.B u.ht) u.d)

def joinedClean (u : StageRun P A o Z G N s top R) : Test E (u.p.signals.env.prod u.A₂) :=
  pairedTest (seedCleanRun u) u.reserve

def cleanIncome (u : StageRun P A o Z G N s top R) {Y₃ : Type} [Finite Y₃] [Nonempty Y₃]
    {A₃ : Env Y₃} (P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃ (rk+rk) Z)
    (h : Fin (rk+rk) → ℝ) : ℝ :=
  (P.C.cost (P₀.xTest (joinedClean u) h) - P.C.cost (joinedClean u)) / u.p.signals.scale

theorem warmUB_withSide {E' X' Y' : Type} [Field E'] [NumberField E']
    [Finite X'] [Nonempty X'] [Finite Y'] [Nonempty Y']
    {A' : Env X'} {B' : Env Y'} (U' : Test E' B') (Q' : Test E' (A'.prod B'))
    {v : FinPlace E'} {κ c : ℝ} {T₁ T₂ : Test E' A'} (h : WarmUB v κ T₁ T₂ c) :
    WarmUB v κ (withSide U' Q' T₁) (withSide U' Q' T₂) c := by
  unfold withSide
  exact warmUB_add_common_right (h.pull Env.local_fst) _

omit [IsTotallyComplex E] in
private theorem scheduledPlan_aux_eq_withSide {N : ℕ} {P : WindowPrice.System E}
    (p : Assembly P A G N) (Q₁ : Test E p.signals.env) :
    (p.signals.scheduledPlan hζ V U fee D A (p.aux Q₁)).test =
      withSide p.U₁ Q₁
        (((loaded p.B p.F p.Y p.flatY).scheduledPlan hζ V U fee D A
          (primaryAux p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T)).test) :=
  full_plan p.B p.F p.Y p.flatY hζ V U fee D A 0 p.tracks p.old N p.T p.U₁ Q₁

theorem warmUB_seedCleanRun_to_seedTest (u : StageRun P A o Z G N s top R) :
    WarmUB P.v₀ 0 (seedCleanRun u) u.seedTest (edgeBill u.p.B hζ V U fee D A) := by
  dsimp only [StageRun.seedTest, StageRun.c]
  rw [scheduledPlan_aux_eq_withSide u.p]
  exact warmUB_withSide u.p.U₁ (basal (boardValues_typed u.B u.ht) u.d)
    (warmUB_seedCleanBase_to_stageLoad u.p)

theorem warmUB_seedTest_to_seedCleanRun (u : StageRun P A o Z G N s top R) :
    WarmUB P.v₀ 0 u.seedTest (seedCleanRun u) (edgeBill u.p.B hζ V U fee D A) := by
  dsimp only [StageRun.seedTest, StageRun.c]
  rw [scheduledPlan_aux_eq_withSide u.p]
  exact warmUB_withSide u.p.U₁ (basal (boardValues_typed u.B u.ht) u.d)
    (warmUB_stageLoad_to_seedCleanBase u.p)

theorem warmUB_joinedClean_to_joined (u : StageRun P A o Z G N s top R) :
    WarmUB P.v₀ 0 (joinedClean u) u.joined (edgeBill u.p.B hζ V U fee D A) := by
  unfold joinedClean StageRun.joined pairedTest
  exact warmUB_add_common_right ((warmUB_seedCleanRun_to_seedTest u).pull Env.local_fst) _

theorem warmUB_joined_to_joinedClean (u : StageRun P A o Z G N s top R) :
    WarmUB P.v₀ 0 u.joined (joinedClean u) (edgeBill u.p.B hζ V U fee D A) := by
  unfold joinedClean StageRun.joined pairedTest
  exact warmUB_add_common_right ((warmUB_seedTest_to_seedCleanRun u).pull Env.local_fst) _

theorem abs_income_sub_cleanIncome (u : StageRun P A o Z G N s top R)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃ (rk+rk) Z)
    (h : Fin (rk+rk) → ℝ) :
    |u.income P₀ (P.C.cost u.seedTest) h - cleanIncome u P₀ h| ≤
      2 * edgeBill u.p.B hζ V U fee D A / u.p.signals.scale := by
  rw [u.income_base P₀ h, cleanIncome]
  have h1 := P.C_transfer.cost_le_of_ub (warmUB_joined_to_joinedClean u)
  have h2 := P.C_transfer.cost_le_of_ub (warmUB_joinedClean_to_joined u)
  have hx1 : WarmUB P.v₀ 0 (P₀.xTest u.joined h) (P₀.xTest (joinedClean u) h)
      (edgeBill u.p.B hζ V U fee D A) :=
    warmUB_add_common_right (warmUB_joined_to_joinedClean u) _
  have hx2 : WarmUB P.v₀ 0 (P₀.xTest (joinedClean u) h) (P₀.xTest u.joined h)
      (edgeBill u.p.B hζ V U fee D A) :=
    warmUB_add_common_right (warmUB_joinedClean_to_joined u) _
  have h3 := P.C_transfer.cost_le_of_ub hx1
  have h4 := P.C_transfer.cost_le_of_ub hx2
  have hs := u.p.signals.scale_pos
  have hnum : |(P.C.cost (P₀.xTest u.joined h) - P.C.cost u.joined) -
      (P.C.cost (P₀.xTest (joinedClean u) h) - P.C.cost (joinedClean u))| ≤
      2 * edgeBill u.p.B hζ V U fee D A :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sub_div, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right hnum hs.le

theorem abs_income_sub_cleanIncome_rate (u : StageRun P A o Z G N s top R)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃ (rk+rk) Z)
    (h : Fin (rk+rk) → ℝ) :
    |u.income P₀ (P.C.cost u.seedTest) h - cleanIncome u P₀ h| ≤
      2 * (edgeCount hζ V U fee D A * (4 * eps G * u.p.B.H)) := by
  refine (abs_income_sub_cleanIncome u P₀ h).trans ?_
  have he := edge_small u.p.B hζ V U fee D A u.p.hb
  have hs : u.p.signals.scale = u.p.B.scale := rfl
  rw [hs, div_le_iff₀ u.p.B.scale_pos]
  linarith

omit [IsTotallyComplex E] in
theorem leftBase_joinedClean_read_eq (u : StageRun P A o Z G N s top R)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    {P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃ (rk+rk) Z}
    {e' e₀ e₁ : Fin rk ≃ Γ} {a' : Bool} {L₀ : Matrix (Γ) (Γ) (𝓞 E)}
    (p_align : Aligned P₀ e' e₀ e₁ a' L₀ u.d u.B.c (boardValues u.B) u.z)
    {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) :
    (P₀.leftBase (joinedClean u)).read L = (joinedClean u).read L := by
  unfold RowProgram.leftBase
  rw [Test.read_add]
  refine sup_eq_left.mpr ?_
  unfold rowTest
  rw [Test.read_sum]
  refine Finset.sup_le fun i _ => ?_
  rw [Test.read_sum]
  refine Finset.sup_le fun j _ => ?_
  obtain ⟨j', rfl⟩ := (finSumFinEquiv (m := rk) (n := rk)).surjective j
  cases j' with
  | inl l =>
    have hval : ∀ y, P₀.Φ i (basis (finSumFinEquiv (Sum.inl l))) y =
        boardValues u.B i y.1 (e₀ l) := fun y => p_align.basis_main i l y
    have htap : Test.tap ⟨P₀.c i, P₀.Φ i (basis (finSumFinEquiv (Sum.inl l))),
        (P₀.active i _).mono (P₀.c i).le, 0⟩ (P₀.d i) =
        (Test.tap ⟨u.B.c i, fun x => boardValues u.B i x (e₀ l),
          ((boardValues_typed u.B u.ht i).post fun r => r (e₀ l)), 0⟩
          (u.d i)).pull (Env.local_fst (B := u.A₂)) := by
      rw [Test.tap, Test.pull_run]
      refine congrArg₂ Test.tap (Tap.ext (congrFun p_align.hc i) (funext hval) rfl)
        (congrFun p_align.hd i)
    rw [htap]
    have hst : (Test.tap ⟨u.B.c i, fun x => boardValues u.B i x (e₀ l),
        ((boardValues_typed u.B u.ht i).post fun r => r (e₀ l)), 0⟩
        (u.d i)).read L ≤ (basal (boardValues_typed u.B u.ht) u.d).read L := by
      have h1 : Test.tap ⟨u.B.c i, fun x => boardValues u.B i x (e₀ l),
          ((boardValues_typed u.B u.ht i).post fun r => r (e₀ l)), 0⟩
          (u.d i) ≤ stamp (boardValues_typed u.B u.ht i) (u.d i) 0 := by
        unfold stamp
        rw [← Finset.add_sum_erase univ _ (mem_univ (e₀ l))]
        exact le_self_add
      have h2 : stamp (boardValues_typed u.B u.ht i) (u.d i) 0 ≤
          basal (boardValues_typed u.B u.ht) u.d := by
        unfold basal
        rw [← Finset.add_sum_erase univ _ (mem_univ i)]
        exact le_self_add
      obtain ⟨V₁, hV₁⟩ := exists_add_of_le (h1.trans h2)
      rw [hV₁, Test.read_add]
      exact le_sup_left
    have hseed : (basal (boardValues_typed u.B u.ht) u.d).read L ≤ (seedCleanRun u).read L :=
      le_withSide_self u.p.U₁ (basal (boardValues_typed u.B u.ht) u.d) (assemblySeedCleanBase u.p) L
    have hle : ((Test.tap ⟨u.B.c i, fun x => boardValues u.B i x (e₀ l),
        ((boardValues_typed u.B u.ht i).post fun r => r (e₀ l)), 0⟩
        (u.d i)).pull (Env.local_fst (B := u.A₂))).read L ≤
        ((seedCleanRun u).pull (Env.local_fst (B := u.A₂))).read L := by
      rw [Test.read_pull, Test.read_pull]
      exact Read.comap_mono (.of_forall fun _ => Env.local_fst) (hst.trans hseed)
    refine hle.trans ?_
    rw [joinedClean, pairedTest, Test.read_add]
    exact le_sup_left
  | inr l =>
    have hval : ∀ y, P₀.Φ i (basis (finSumFinEquiv (Sum.inr l))) y =
        u.z i y.2 (e₁ l) := fun y => p_align.basis_reserve i l y
    have htap : Test.tap ⟨P₀.c i, P₀.Φ i (basis (finSumFinEquiv (Sum.inr l))),
        (P₀.active i _).mono (P₀.c i).le, 0⟩ (P₀.d i) =
        (Test.tap ⟨u.B.c i, fun x => u.z i x (e₁ l),
          ((u.hz i).post fun r => r (e₁ l)), 0⟩
          (u.d i)).pull (Env.local_snd (A := u.p.signals.env)) := by
      rw [Test.tap, Test.pull_run]
      refine congrArg₂ Test.tap (Tap.ext (congrFun p_align.hc i) (funext hval) rfl)
        (congrFun p_align.hd i)
    rw [htap]
    have hres : (Test.tap ⟨u.B.c i, fun x => u.z i x (e₁ l),
        ((u.hz i).post fun r => r (e₁ l)), 0⟩
        (u.d i)).read L ≤ u.reserve.read L := by
      have h1 : Test.tap ⟨u.B.c i, fun x => u.z i x (e₁ l),
          ((u.hz i).post fun r => r (e₁ l)), 0⟩
          (u.d i) ≤ stamp (u.hz i) (u.d i) 0 := by
        unfold stamp
        rw [← Finset.add_sum_erase univ _ (mem_univ (e₁ l))]
        exact le_self_add
      have h2 : stamp (u.hz i) (u.d i) 0 ≤ u.reserve := by
        unfold StageRun.reserve footing
        have hsum : stamp (u.hz i) (u.d i) 0 ≤ ∑ k, stamp (u.hz k) (u.d k) 0 := by
          rw [← Finset.add_sum_erase univ _ (mem_univ i)]
          exact le_self_add
        exact hsum.trans (le_self_add.trans le_add_self)
      obtain ⟨V₁, hV₁⟩ := exists_add_of_le (h1.trans h2)
      rw [hV₁, Test.read_add]
      exact le_sup_left
    have hle : ((Test.tap ⟨u.B.c i, fun x => u.z i x (e₁ l),
        ((u.hz i).post fun r => r (e₁ l)), 0⟩
        (u.d i)).pull (Env.local_snd (A := u.p.signals.env))).read L ≤
        (u.reserve.pull (Env.local_snd (A := u.p.signals.env))).read L := by
      rw [Test.read_pull, Test.read_pull]
      exact Read.comap_mono (.of_forall fun _ => Env.local_snd) hres
    refine hle.trans ?_
    rw [joinedClean, pairedTest, Test.read_add]
    exact le_sup_right

omit [IsTotallyComplex E] in
theorem cost_leftBase_joinedClean (u : StageRun P A o Z G N s top R)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    {P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃ (rk+rk) Z}
    {e' e₀ e₁ : Fin rk ≃ Γ} {a' : Bool} {L₀ : Matrix (Γ) (Γ) (𝓞 E)}
    (p_align : Aligned P₀ e' e₀ e₁ a' L₀ u.d u.B.c (boardValues u.B) u.z) :
    P.C.cost (P₀.leftBase (joinedClean u)) = P.C.cost (joinedClean u) :=
  P.C_transfer.cost_congr fun L => leftBase_joinedClean_read_eq u p_align L

omit [IsTotallyComplex E] in
set_option maxHeartbeats 800000 in
theorem split_gain_eq_cleanIncome
    {b : ℕ} {p_idx : Fin G} {u₀ : Fin ((rk+rk)+(rk+rk))}
    (u : StageRun P A o (Fin b × OtherWords (m := fun _ : Fin G => (rk+rk)+(rk+rk)) p_idx u₀) G N s top R)
    [Fintype u.Y₂]
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃ (rk+rk)
      (Fin b × OtherWords (m := fun _ : Fin G => (rk+rk)+(rk+rk)) p_idx u₀))
    {e' e₀ e₁ : Fin rk ≃ Γ} {a' : Bool} {L_mat : Matrix (Γ) (Γ) (𝓞 E)}
    (p_align : Aligned P₀ e' e₀ e₁ a' L_mat u.d u.B.c (boardValues u.B) u.z)
    {Λ : Type} {Y_act Y_blank : Type} [Fintype Y_act] [Nonempty Y_act]
    [Fintype Y_blank] [Nonempty Y_blank]
    {A_act : Env Y_act} {A_blank : Env Y_blank}
    (F : Split E Λ (A_act.prod u.A₂) A_blank b p_idx u₀)
    {σ : Type} (x : State E σ G ((rk+rk)+(rk+rk))) (D₁ H : ℝ)
    (L₀ : Factor E (rk+rk)) (h : Fin (rk+rk) → ℝ) (j : Λ)
    (π₁ : Y_act → u.p.signals.S) (hf₁ : A_act.Local u.p.signals.env π₁)
    (hcost : ∀ T : Test E (u.p.signals.env.prod u.A₂),
      P.C.cost (T.pull (local_prod_fst (A₂ := u.A₂) hf₁)) = P.C.cost T)
    (hs_scale : F.scale = u.p.signals.scale)
    (hs_S : F.S j = (joinedClean u).pull (local_prod_fst (A₂ := u.A₂) hf₁))
    (hs_c : ∀ i, F.c i.1 = P₀.c i)
    (hs_d : ∀ i, laneBase (m := fun _ : Fin G => (rk+rk)+(rk+rk)) p_idx u₀ D₁ x.step i.2 = P₀.d i)
    (hs_M : P₀.M = L₀)
    (hs_Phi : ∀ i v y, (F.f i.1 (halfCoeffs p_idx u₀ x.mat i.2 v)) y = P₀.Φ i v (π₁ y.1, y.2)) :
    F.gain P x D₁ H L₀ h j = cleanIncome u P₀ h := by
  let hloc := local_prod_fst (A₂ := u.A₂) hf₁
  have hx : (F.program x D₁ L₀ 0 (evenDepth (rk+rk) H)).xTest (F.S j) h =
      (P₀.xTest (joinedClean u) h).pull hloc := by
    unfold RowProgram.xTest rowTest
    rw [hs_S, map_add, map_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Test.tap, Test.pull_run]
    refine congrArg₂ Test.tap (Tap.ext (hs_c i) (funext fun y => ?_) rfl) ?_
    · change (F.f i.1 (halfCoeffs p_idx u₀ x.mat i.2 (L₀ l))) y = P₀.Φ i (P₀.M l) (π₁ y.1, y.2)
      rw [hs_M, hs_Phi]
    · exact congrArg (· + h l) (hs_d i)
  have hlb : (F.program x D₁ 0 0 0).leftBase (F.S j) =
      (P₀.leftBase (joinedClean u)).pull hloc := by
    unfold RowProgram.leftBase rowTest
    rw [hs_S, map_add, map_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Test.tap, Test.pull_run]
    refine congrArg₂ Test.tap (Tap.ext (hs_c i) (funext fun y => ?_) rfl) ?_
    · exact hs_Phi i (basis l) y
    · exact hs_d i
  dsimp only [Split.gain, Split.take, Split.leftPay]
  rw [hx, hlb, hcost, hcost, cost_leftBase_joinedClean u p_align, hs_scale, cleanIncome, sub_div]

omit [IsTotallyComplex E] in
theorem programFit_of_clean_fit
    (b_vec : Whole m k → ℝ)
    {Λ : Type} [Fintype Λ] [Nonempty Λ] {steps : Λ → ℕ}
    (u : ∀ j, StageRun P A o Z G N (steps j) top R) (B : Λ → ℝ) (δ : ℝ)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (e₀ : Fin rk ≃ Γ)
    (P₀ : ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk+rk) Z)
    {ε_clean ε_tr : ℝ}
    (hclean : ∀ h ∈ orderedBox (rk+rk) R,
      |(𝔼 j, physicalBill A.m (fun σ x => graphOrder (N := Coordinates (2*N) (Whole m k))
          (fun i => A.orders i σ x))
          (Fintype.card (Parts X Y)) (baseSizes E (Coordinates (2*N) (Whole m k)) b_vec) δ (B j) e₀ (P₀ j).M h) -
        (𝔼 j, cleanIncome (u j) (P₀ j) h)| ≤ ε_clean)
    (htr : ∀ j, ∀ h ∈ orderedBox (rk+rk) R,
      |(u j).income (P₀ j) (P.C.cost (u j).seedTest) h - cleanIncome (u j) (P₀ j) h| ≤ ε_tr) :
    StageRun.ProgramFit b_vec u B δ e₀ P₀ (ε_clean + ε_tr) := by
  intro h hh
  have h1 := hclean h hh
  have h2 : |(𝔼 j, cleanIncome (u j) (P₀ j) h) -
      (𝔼 j, (u j).income (P₀ j) (P.C.cost (u j).seedTest) h)| ≤ ε_tr := by
    rw [← expect_sub_distrib, expect_eq_sum_div_card]
    have hc : (0 : ℝ) < (univ : Finset Λ).card := by
      exact_mod_cast Finset.card_pos.mpr univ_nonempty
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Λ => ε_tr) fun j _ => ?_).trans_eq ?_
    · rw [abs_sub_comm]
      exact htr j h hh
    · simp [nsmul_eq_mul, mul_comm]
  exact (abs_sub_le _ (𝔼 j, cleanIncome (u j) (P₀ j) h) _).trans (add_le_add h1 h2)

end StageRunTransfer

end

end Erdos137.FinalStage

#print axioms Erdos137.FinalStage.cost_pull_pi_eval
#print axioms Erdos137.FinalStage.cost_pull_pi_prod
#print axioms Erdos137.FinalStage.assembly_baseWindows_le_archive
#print axioms Erdos137.FinalStage.assembly_margin_compl_eq_edgeBill
#print axioms Erdos137.FinalStage.warmUB_joinedClean_to_joined
#print axioms Erdos137.FinalStage.warmUB_joined_to_joinedClean
#print axioms Erdos137.FinalStage.abs_income_sub_cleanIncome
#print axioms Erdos137.FinalStage.abs_income_sub_cleanIncome_rate
#print axioms Erdos137.FinalStage.leftBase_joinedClean_read_eq
#print axioms Erdos137.FinalStage.split_gain_eq_cleanIncome
#print axioms Erdos137.FinalStage.programFit_of_clean_fit
