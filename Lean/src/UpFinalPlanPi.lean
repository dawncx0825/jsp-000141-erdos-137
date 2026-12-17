import UpTensorJoinStep
import ScalarFrameCarryLive
import ScalarFramePriorRealize
import ScalarFrameEndBounds
import ScalarFrameFeeFinal
import ScalarFrameEndFee
import UpTensorJoinPage
import UpJetMarkTape

namespace Erdos137.FinalPlan

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open scoped Classical BigOperators

noncomputable section

/-! ## Section 1: `Env.pi`, `Test`, and `Env.IsIso` helpers -/

section Helpers

theorem localPi {ι : Type} [Finite ι] {X : ι → Type} (A : ∀ i, Env (X i)) (i : ι) :
    (Env.pi A).Local (A i) (fun x => x i) :=
  fun _ _ _ h => h i

def testPi {K ι : Type} [Field K] [Fintype ι] {X : ι → Type} {A : ∀ i, Env (X i)}
    (t : ∀ i, Test K (A i)) : Test K (Env.pi A) :=
  ∑ i, (t i).pull (localPi A i)

theorem test_taps_add {K X : Type} [Field K] {A : Env X} {t u : Test K A}
    (ht : t.Taps) (hu : u.Taps) : (t + u).Taps :=
  (Test.all_add t u _).mpr ⟨ht, hu⟩

theorem test_taps_sum {K X ι : Type} [Field K] {A : Env X} (s : Finset ι)
    (t : ι → Test K A) (ht : ∀ i ∈ s, (t i).Taps) : (∑ i ∈ s, t i).Taps := by
  induction s using Finset.induction_on with
  | empty => simp [Test.Taps]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact test_taps_add (ht i (mem_insert_self i s))
      (ih fun j hj => ht j (mem_insert_of_mem hj))

theorem test_pure_add {K X : Type} [Field K] {A : Env X} {t u : Test K A}
    (ht : t.Pure) (hu : u.Pure) : (t + u).Pure :=
  (Test.all_add t u _).mpr ⟨ht, hu⟩

theorem test_pure_sum {K X ι : Type} [Field K] {A : Env X} (s : Finset ι)
    (t : ι → Test K A) (ht : ∀ i ∈ s, (t i).Pure) : (∑ i ∈ s, t i).Pure := by
  induction s using Finset.induction_on with
  | empty => simp [Test.Pure]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact test_pure_add (ht i (mem_insert_self i s))
      (ih fun j hj => ht j (mem_insert_of_mem hj))

theorem test_pull_taps {K X Y : Type} [Field K] {A : Env X} {B : Env Y}
    {f : Y → X} (hf : B.Local A f) (t : Test K A) (ht : t.Taps) :
    (t.pull hf).Taps := by
  induction t using Test.induct2 with
  | zero => simp [Test.Taps]
  | tap x h =>
    rw [Test.tap, Test.pull_run, Cmd.pull]
    exact Test.all_tap _ _ _
  | win w D h => exact False.elim ((Test.all_win (fun _ => False) w D h).mp ht)
  | add a b ha hb =>
    rw [map_add]
    have hab := (Test.all_add a b _).mp ht
    exact test_taps_add (ha hab.1) (hb hab.2)

theorem test_pull_pure {K X Y : Type} [Field K] {A : Env X} {B : Env Y}
    {f : Y → X} (hf : B.Local A f) (t : Test K A) (ht : t.Pure) :
    (t.pull hf).Pure := by
  induction t using Test.induct2 with
  | zero => simp [Test.Pure]
  | tap x h =>
    rw [Test.tap, Test.pull_run, Cmd.pull]
    exact Test.all_tap _ _ _
  | win w D h =>
    rw [Test.win, Test.pull_run, Cmd.pull]
    have h0 := (Test.all_win (fun u => u.d = 1 ∧ u.tau = 0) w D h).mp ht
    exact (Test.all_win (fun u => u.d = 1 ∧ u.tau = 0) (w.pull hf) D h).mpr h0
  | add a b ha hb =>
    rw [map_add]
    have hab := (Test.all_add a b _).mp ht
    exact test_pure_add (ha hab.1) (hb hab.2)

theorem testPi_taps {K ι : Type} [Field K] [Fintype ι] {X : ι → Type}
    {A : ∀ i, Env (X i)} (t : ∀ i, Test K (A i)) (ht : ∀ i, (t i).Taps) :
    (testPi t).Taps :=
  test_taps_sum univ _ fun i _ => test_pull_taps (localPi A i) (t i) (ht i)

theorem testPi_pure {K ι : Type} [Field K] [Fintype ι] {X : ι → Type}
    {A : ∀ i, Env (X i)} (t : ∀ i, Test K (A i)) (ht : ∀ i, (t i).Pure) :
    (testPi t).Pure :=
  test_pure_sum univ _ fun i _ => test_pull_pure (localPi A i) (t i) (ht i)

theorem testPi_scale {K ι : Type} [Field K] [Fintype ι] {X : ι → Type}
    {A : ∀ i, Env (X i)} (t : ∀ i, Test K (A i)) (g : ℝ) :
    (testPi t).scale g = testPi (fun i => (t i).scale g) := by
  simp only [testPi, map_sum, Test.pull_scale]

theorem testPi_read {K ι : Type} [Field K] [NumberField K] [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (t : ∀ i, Test K (A i)) :
    (testPi t).read L = Finset.univ.sup (fun i => ((t i).read L).comap (fun _ x => x i)) := by
  simp only [testPi, Test.read_sum]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [Test.read_pull]

theorem sees_testPi {K ι : Type} [Field K] [NumberField K] [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
    {t : ∀ i, Test K (A i)} {z : W.Val (fun _ => ∀ i, X i)} :
    W.Sees ((testPi t).read L) z ↔ ∀ i, W.Sees ((t i).read L) (fun a w => z a w i) := by
  rw [testPi_read, World.sees_finset_sup]
  constructor
  · intro h i
    exact ((World.sees_comap (.of_forall fun _ => localPi A i)).mp (h.2 i (mem_univ i))).2
  · intro h
    have hz : W.Assigns (fun _ => Env.pi A) z :=
      World.assigns_pi.mpr fun i => (h i).assigns
    refine ⟨hz, fun i _ => ?_⟩
    exact (World.sees_comap (.of_forall fun _ => localPi A i)).mpr ⟨hz, h i⟩

theorem isIso_refl {X : Type} (A : Env X) : A.IsIso A (Equiv.refl X) :=
  fun _ _ _ => Iff.rfl

theorem isIso_prod {X₁ Y₁ X₂ Y₂ : Type} {A₁ : Env X₁} {B₁ : Env Y₁}
    {A₂ : Env X₂} {B₂ : Env Y₂} {e₁ : X₁ ≃ Y₁} {e₂ : X₂ ≃ Y₂}
    (h₁ : A₁.IsIso B₁ e₁) (h₂ : A₂.IsIso B₂ e₂) :
    (A₁.prod A₂).IsIso (B₁.prod B₂) (e₁.prodCongr e₂) :=
  fun I x y => and_congr (h₁ I x.1 y.1) (h₂ I x.2 y.2)

theorem isIso_piCongrRight {ι : Type} [Finite ι] {X Y : ι → Type}
    {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} (e : ∀ i, X i ≃ Y i)
    (he : ∀ i, (A i).IsIso (B i) (e i)) :
    (Env.pi A).IsIso (Env.pi B) (Equiv.piCongrRight e) :=
  fun I x y => forall_congr' fun i => he i I (x i) (y i)

def piProdEquiv {ι : Type} (X Y : ι → Type) : (∀ i, X i × Y i) ≃ (∀ i, X i) × (∀ i, Y i) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem isIso_prodPi {ι : Type} [Finite ι] {X Y : ι → Type}
    (A : ∀ i, Env (X i)) (B : ∀ i, Env (Y i)) :
    ((Env.pi A).prod (Env.pi B)).IsIso (Env.pi fun i => (A i).prod (B i))
      ((piProdEquiv X Y).symm) :=
  fun _ _ _ => ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem read_comap_comp_fn {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
    {A : Env X} {B : Env Y} {C : Env Z}
    {f : Y → X} {g : Z → Y} (hf : B.Local A f) (hg : C.Local B g)
    (R : Read L (fun _ => A)) :
    (R.comap (fun _ => f ∘ g) : Read L (fun _ => C)) =
      ((R.comap (fun _ => f) : Read L (fun _ => B)).comap (fun _ => g) : Read L (fun _ => C)) :=
  (Read.comap_comap (.of_forall fun _ => hf) (.of_forall fun _ => hg) R).symm

theorem read_comap_eq {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {f g : Y → X} (hfg : f = g)
    (R : Read L (fun _ => A)) :
    (R.comap (fun _ => f) : Read L (fun _ => B)) = R.comap (fun _ => g) := by
  subst hfg; rfl

end Helpers

/-! ## Section 2: `stageRelabel`, `robustRelabel`, `stageRelabelProj`, `fleetRelabelProj` -/

section Relabel

@[reducible] def stageRelabel {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    {A : Env X} (P : Shadow.Stage K A)
    {Y' : Type} [Finite Y'] [Nonempty Y'] (env' : Env Y') (proj' : Y' → X)
    (aux' : Test K env') (taps' : aux'.Taps) (base' err' : ℝ)
    (e : Y' ≃ P.Y) (iso : env'.IsIso P.env e)
    (proj_eq : ∀ y, proj' y = P.proj (e y))
    (base_eq : base' = P.base) (err_eq : err' = P.err)
    (aux_eq : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (a : ℝ),
      (aux'.scale a).read L = ((P.aux.scale a).read L).comap (fun _ => e)) :
    Shadow.Stage K A where
  Y := Y'
  env := env'
  proj := proj'
  loc := fun _ _ _ h => by
    rw [proj_eq, proj_eq]
    exact P.loc ((iso _ _ _).mp h)
  aux := aux'
  taps := taps'
  base := base'
  err := err'
  extn {v κ} L {a} ha := by
    have hloc' : env'.Local A proj' := fun _ _ _ h => by
      rw [proj_eq, proj_eq]
      exact P.loc ((iso _ _ _).mp h)
    have hproj : proj' = P.proj ∘ e := funext proj_eq
    have he_inv : proj' ∘ e.symm = P.proj :=
      funext fun z => by dsimp; rw [proj_eq, Equiv.apply_symm_apply]
    refine ⟨hloc', ?_, ?_⟩
    · intro r s d hyp
      rw [aux_eq L a] at hyp
      have hyp' := Read.UB.comap (.of_forall fun _ => iso.symm.local) hyp
      have hre : ∀ t : Read L.series (fun _ => A),
          ((t.comap (fun _ => proj') : Read L.series (fun _ => env')).comap
            (fun _ => e.symm) : Read L.series (fun _ => P.env)) = t.comap (fun _ => P.proj) := by
        intro t
        rw [Read.comap_comap (.of_forall fun _ => hloc') (.of_forall fun _ => iso.symm.local)]
        exact read_comap_eq he_inv t
      have haux : ((((P.aux.scale a).read L).comap (fun _ => e) : Read L.series (fun _ => env')).comap
          (fun _ => e.symm) : Read L.series (fun _ => P.env)) = (P.aux.scale a).read L := by
        rw [Read.comap_comap (.of_forall fun _ => iso.local) (.of_forall fun _ => iso.symm.local)]
        have hid : (fun (_ : L.ι) (z : P.Y) => e (e.symm z)) = fun _ => id :=
          funext fun _ => funext fun z => Equiv.apply_symm_apply e z
        rw [hid]
        exact Read.comap_id _
      rw [Read.comap_sup (.of_forall fun _ => iso.symm.local), hre r, hre s, haux] at hyp'
      rw [err_eq]
      exact (P.extn L ha).ub hyp'
    · intro r s d hyp
      rw [aux_eq L a] at hyp
      have hre' : ∀ t : Read L.series (fun _ => A),
          (t.comap (fun _ => proj') : Read L.series (fun _ => env')) =
            ((t.comap (fun _ => P.proj) : Read L.series (fun _ => P.env)).comap
              (fun _ => e) : Read L.series (fun _ => env')) := by
        intro t
        rw [read_comap_eq hproj t]
        exact (Read.comap_comap (.of_forall fun _ => P.loc) (.of_forall fun _ => iso.local) t).symm
      have hyp_P : (r.comap (fun _ => P.proj) : Read L.series (fun _ => P.env)).Bound
          (s.comap (fun _ => P.proj) ⊔ (P.aux.scale a).read L) d := by
        intro U
        have hT := hyp (U.comap (fun _ => e))
        rw [hre' r, hre' s,
            ← Read.comap_sup (.of_forall fun _ => iso.local),
            ← Read.comap_sup (.of_forall fun _ => iso.local),
            ← Read.comap_sup (.of_forall fun _ => iso.local),
            Read.cost_comap (.of_forall fun _ => iso),
            Read.cost_comap (.of_forall fun _ => iso)] at hT
        exact hT
      rw [err_eq]
      exact (P.extn L ha).bound hyp_P
  balance {v κ} L {a} ha V := by
    have hproj : proj' = P.proj ∘ e := funext proj_eq
    have hV : (V.comap (fun _ => proj') : Read L.series (fun _ => env')) =
        ((V.comap (fun _ => P.proj) : Read L.series (fun _ => P.env)).comap
          (fun _ => e) : Read L.series (fun _ => env')) := by
      rw [read_comap_eq hproj V]
      exact (Read.comap_comap (.of_forall fun _ => P.loc) (.of_forall fun _ => iso.local) V).symm
    rw [aux_eq L a, hV, ← Read.comap_sup (.of_forall fun _ => iso.local),
        Read.cost_comap (.of_forall fun _ => iso), base_eq, err_eq]
    exact P.balance L ha V

theorem robustRelabel {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    {A : Env X} {P : Shadow.Stage K A} (hrob : Robust P)
    {Y' : Type} [Finite Y'] [Nonempty Y'] {env' : Env Y'} {proj' : Y' → X}
    {aux' : Test K env'} {taps' : aux'.Taps} {base' err' : ℝ}
    {e : Y' ≃ P.Y} (iso : env'.IsIso P.env e)
    (proj_eq : ∀ y, proj' y = P.proj (e y))
    (base_eq : base' = P.base) (err_eq : err' = P.err)
    (aux_eq : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (a : ℝ),
      (aux'.scale a).read L = ((P.aux.scale a).read L).comap (fun _ => e)) :
    Robust (stageRelabel P env' proj' aux' taps' base' err' e iso proj_eq base_eq err_eq aux_eq) where
  prod := by
    obtain ⟨p⟩ := hrob.prod
    exact ⟨⟨p.D, p.env, e.trans p.equiv, iso.trans p.iso, fun y => by
      change (p.equiv (e y)).1 = proj' y
      rw [p.proj, proj_eq]⟩⟩
  low L Y _ _ N V := by
    let eN := e.prodCongr (Equiv.refl Y)
    let isoP := isIso_prod iso (isIso_refl N)
    have hloc1 : (P.env.prod N).Local (A.prod N) (outside P) :=
      fun _ _ _ h => ⟨P.loc h.1, h.2⟩
    have hout : (fun z : Y' × Y => outside P (eN z)) =
        outside (stageRelabel P env' proj' aux' taps' base' err' e iso proj_eq base_eq err_eq aux_eq) :=
      funext fun z => Prod.ext (proj_eq z.1).symm rfl
    have h1 : (V.comap (fun _ => outside (stageRelabel P env' proj' aux' taps' base' err' e iso proj_eq base_eq err_eq aux_eq)) :
        Read L.series (fun _ => env'.prod N)) =
        ((V.comap (fun _ => outside P) : Read L.series (fun _ => P.env.prod N)).comap
          (fun _ => eN) : Read L.series (fun _ => env'.prod N)) := by
      have hc := (Read.comap_comap (.of_forall fun _ => hloc1) (.of_forall fun _ => isoP.local) V).symm
      exact (read_comap_eq hout.symm V).trans hc
    have h2 : ((aux'.read L).left (fun _ => N) : Read L.series (fun _ => env'.prod N)) =
        (((P.aux.read L).left (fun _ => N) : Read L.series (fun _ => P.env.prod N)).comap
          (fun _ => eN) : Read L.series (fun _ => env'.prod N)) := by
      have haux := aux_eq L 1
      rw [Test.scale_one, Test.scale_one] at haux
      rw [Read.left, haux, Read.comap_comap (.of_forall fun _ => iso.local) (.of_forall fun _ => Env.local_fst),
          Read.left, Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => isoP.local)]
      rfl
    change V.cost + Asymptotic.const L.U base' ≤ _
    rw [h1, h2, ← Read.comap_sup (.of_forall fun _ => isoP.local),
        Read.cost_comap (.of_forall fun _ => isoP), base_eq]
    exact hrob.low L N V
  high L := by
    have haux := aux_eq L 1
    rw [Test.scale_one, Test.scale_one] at haux
    change (aux'.read L).UB ⊥ (Asymptotic.const L.U (base' + err'))
    rw [haux, base_eq, err_eq, ← Read.comap_bot (.of_forall fun _ => iso.local)]
    exact (hrob.high L).comap (.of_forall fun _ => iso.local)

@[reducible] def stageRelabelProj {K X Z : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    [Finite Z] [Nonempty Z] {A : Env X} {B : Env Z} (P : Shadow.Stage K A) (e : Z ≃ X)
    (iso : B.IsIso A e) : Shadow.Stage K B where
  Y := P.Y
  env := P.env
  proj := e.symm ∘ P.proj
  loc := iso.symm.local.comp P.loc
  aux := P.aux
  taps := P.taps
  base := P.base
  err := P.err
  extn {v κ} L {a} ha := by
    refine ⟨iso.symm.local.comp P.loc, ?_, ?_⟩
    · intro r s d hyp
      have hr : (r.comap (fun _ => e.symm ∘ P.proj) : Read L.series (fun _ => P.env)) =
          ((r.comap (fun _ => e.symm) : Read L.series (fun _ => A)).comap
            (fun _ => P.proj) : Read L.series (fun _ => P.env)) :=
        (Read.comap_comap (.of_forall fun _ => iso.symm.local) (.of_forall fun _ => P.loc) r).symm
      have hs : (s.comap (fun _ => e.symm ∘ P.proj) : Read L.series (fun _ => P.env)) =
          ((s.comap (fun _ => e.symm) : Read L.series (fun _ => A)).comap
            (fun _ => P.proj) : Read L.series (fun _ => P.env)) :=
        (Read.comap_comap (.of_forall fun _ => iso.symm.local) (.of_forall fun _ => P.loc) s).symm
      rw [hr, hs] at hyp
      have h0 := (P.extn L ha).ub hyp
      have h1 := Read.UB.comap (.of_forall fun _ => iso.local) h0
      rw [Read.comap_comap (.of_forall fun _ => iso.symm.local) (.of_forall fun _ => iso.local),
          Read.comap_comap (.of_forall fun _ => iso.symm.local) (.of_forall fun _ => iso.local)] at h1
      have hid : (fun (_ : L.ι) (z : Z) => e.symm (e z)) = fun _ => id :=
        funext fun _ => funext fun z => e.symm_apply_apply z
      rw [hid, Read.comap_id, Read.comap_id] at h1
      exact h1
    · intro r s d hyp
      have hr : (r.comap (fun _ => e.symm ∘ P.proj) : Read L.series (fun _ => P.env)) =
          ((r.comap (fun _ => e.symm) : Read L.series (fun _ => A)).comap
            (fun _ => P.proj) : Read L.series (fun _ => P.env)) :=
        (Read.comap_comap (.of_forall fun _ => iso.symm.local) (.of_forall fun _ => P.loc) r).symm
      have hs : (s.comap (fun _ => e.symm ∘ P.proj) : Read L.series (fun _ => P.env)) =
          ((s.comap (fun _ => e.symm) : Read L.series (fun _ => A)).comap
            (fun _ => P.proj) : Read L.series (fun _ => P.env)) :=
        (Read.comap_comap (.of_forall fun _ => iso.symm.local) (.of_forall fun _ => P.loc) s).symm
      rw [hr, hs] at hyp
      have h0 := (P.extn L ha).bound hyp
      intro T
      have hT := h0 (T.comap (fun _ => e.symm))
      rw [← Read.comap_sup (.of_forall fun _ => iso.symm.local),
          ← Read.comap_sup (.of_forall fun _ => iso.symm.local),
          Read.cost_comap (.of_forall fun _ => iso.symm),
          Read.cost_comap (.of_forall fun _ => iso.symm)] at hT
      exact hT
  balance {v κ} L {a} ha V := by
    have hV : (V.comap (fun _ => e.symm ∘ P.proj) : Read L.series (fun _ => P.env)) =
        ((V.comap (fun _ => e.symm) : Read L.series (fun _ => A)).comap
          (fun _ => P.proj) : Read L.series (fun _ => P.env)) :=
      (Read.comap_comap (.of_forall fun _ => iso.symm.local) (.of_forall fun _ => P.loc) V).symm
    rw [hV, ← Read.cost_comap (.of_forall fun _ => iso.symm) V]
    exact P.balance L ha (V.comap (fun _ => e.symm))

theorem robustRelabelProj {K X Z : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    [Finite Z] [Nonempty Z] {A : Env X} {B : Env Z} {P : Shadow.Stage K A} (hrob : Robust P)
    (e : Z ≃ X) (iso : B.IsIso A e) : Robust (stageRelabelProj P e iso) where
  prod := by
    obtain ⟨p⟩ := hrob.prod
    exact ⟨⟨p.D, p.env, p.equiv.trans (e.symm.prodCongr (Equiv.refl _)),
      p.iso.trans (isIso_prod iso.symm (isIso_refl p.env)), fun y => by
        change e.symm (p.equiv y).1 = e.symm (P.proj y)
        rw [p.proj]⟩⟩
  low L Y _ _ N V := by
    let eN := e.symm.prodCongr (Equiv.refl Y)
    let isoN : (A.prod N).IsIso (B.prod N) eN := isIso_prod iso.symm (isIso_refl N)
    let V' : Read L.series (fun _ => A.prod N) := V.comap (fun _ => eN)
    have hV' : V'.cost = V.cost := Read.cost_comap (.of_forall fun _ => isoN) V
    have hlocP : (P.env.prod N).Local (A.prod N) (outside P) :=
      fun _ _ _ h => ⟨P.loc h.1, h.2⟩
    have hcomp : (V'.comap (fun _ => outside P) : Read L.series (fun _ => P.env.prod N)) =
        V.comap (fun _ => outside (stageRelabelProj P e iso)) := by
      rw [Read.comap_comap (.of_forall fun _ => isoN.local) (.of_forall fun _ => hlocP)]
      rfl
    have hlow := hrob.low L N V'
    rw [hV', hcomp] at hlow
    exact hlow
  high L := hrob.high L

@[reducible] def fleetRelabelProj {K X Z P Q : Type} [Field K] [NumberField K] {n : ℕ}
    [Finite X] [Nonempty X] [Finite Z] [Nonempty Z] [Fintype Q]
    {A : Env X} {B : Env Z} {x : Q → P → X → Vec K n}
    {e_r : ℝ} {H : Q → ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {d : ℕ} {T : Finset P} {J : Sector} {s : Finset Q}
    (F : Fleet A x e_r H weight I d T J s) (e : Z ≃ X) (iso : B.IsIso A e) :
    Fleet B (fun q l z => x q l (e z)) e_r H weight I d T J s where
  work := stageRelabelProj F.work e iso
  flat := by
    obtain ⟨D, hD1, hD2, eqv, hproj⟩ := F.flat
    refine ⟨D, hD1, hD2, eqv.trans (e.symm.prodCongr (Equiv.refl _)), fun t => ?_⟩
    change e.symm (F.work.proj t) = e.symm (eqv t).1
    exact congrArg e.symm (hproj t)
  out := F.out
  typed := F.typed
  ok := by
    intro v κ L W y α hy q hq i
    have h := F.ok L W y hy q hq i
    change Branch W e_r weight I (fun l r t w => x q l (e (e.symm (F.work.proj (y t w)))) r)
      (α * H q) d T J fun t w => F.out q (y t w) i
    simp only [Equiv.apply_symm_apply]
    exact h

theorem verifiedRelabelProj {K X Z P Q : Type} [Field K] [NumberField K] {n : ℕ}
    [Finite X] [Nonempty X] [Finite Z] [Nonempty Z] [Fintype Q]
    {A : Env X} {B : Env Z} {x : Q → P → X → Vec K n}
    {e_r : ℝ} {H : Q → ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {d : ℕ} {T : Finset P} {J : Sector} {C : Q → Circuit K P n e_r weight I d T J}
    {F : Fleet A x e_r H weight I d T J univ} (hver : Verified F C)
    (e : Z ≃ X) (iso : B.IsIso A e) :
    Verified (fleetRelabelProj F e iso) C := by
  intro v κ L W z hz q hq
  have h := hver L W z hz q hq
  change Term W (fun l t u => x q l (e (e.symm (F.work.proj (z t u))))) (H q) (C q)
    fun t u => F.out q (z t u)
  simp only [Equiv.apply_symm_apply]
  exact h

end Relabel

/-! ## Section 3: Constructive `L`-uniform `Rebase`, `Pullable`, and `PortableFleet` -/

section PullableSection

structure Rebase {K X Z : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] [Finite Z] [Nonempty Z]
    {A : Env X} (P : Shadow.Stage K A) (B : Env Z) (f : Z → X) : Type 1 where
  work : Shadow.Stage K B
  rob : Robust work
  send : work.Y → P.Y
  comm : ∀ z, f (work.proj z) = P.proj (send z)
  rel : ∀ I z z', work.env.rel I z z' ↔
    B.rel I (work.proj z) (work.proj z') ∧ P.env.rel I (send z) (send z')
  onto : ∀ z y, f z = P.proj y → ∃ w, work.proj w = z ∧ send w = y
  inj : ∀ z z', work.proj z = work.proj z' → send z = send z' → z = z'
  base : work.base = P.base
  err : work.err = P.err
  see : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (a : ℝ) (W : World L.series)
    (z : W.Val (fun _ => work.Y)), W.Assigns (fun _ => work.env) z →
    (W.Sees ((work.aux.scale a).read L) z ↔
      W.Sees ((P.aux.scale a).read L) (fun i w => send (z i w)))

def Pullable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    {A : Env X} (P : Shadow.Stage K A) : Type 1 :=
  ∀ {Z : Type} [Finite Z] [Nonempty Z] {B : Env Z} {f : Z → X}, B.Local A f → Rebase P B f

namespace Rebase

theorem loc {K X Z : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    [Finite Z] [Nonempty Z] {A : Env X} {P : Shadow.Stage K A} {B : Env Z} {f : Z → X}
    (r : Rebase P B f) : r.work.env.Local P.env r.send :=
  fun I x y h => ((r.rel I x y).mp h).2

def start (K : Type) [Field K] [NumberField K]
    {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z]
    {A : Env X} {B : Env Z} {f : Z → X} (hf : B.Local A f) :
    Rebase (Shadow.Stage.start K A) B f where
  work := Shadow.Stage.start K B
  rob := Robust.start K B
  send := f
  comm _ := rfl
  rel _ _ _ := ⟨fun h => ⟨h, hf h⟩, And.left⟩
  onto z _ h := ⟨z, rfl, h⟩
  inj _ _ h _ := h
  base := rfl
  err := rfl
  see L a W z hz := by
    change W.Sees (((0 : Test K B).scale a).read L) z ↔
      W.Sees (((0 : Test K A).scale a).read L) (fun i w => f (z i w))
    rw [map_zero, map_zero]
    erw [Test.read_zero, Test.read_zero, World.sees_bot, World.sees_bot]
    exact iff_of_true hz (hz.map (.of_forall fun _ => hf))

def join {K X Z : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    [Finite Z] [Nonempty Z] {A : Env X} {P : Shadow.Stage K A}
    {Q : Shadow.Stage K P.env} {B : Env Z} {f : Z → X}
    (p : Rebase P B f) (q : Rebase Q p.work.env p.send) :
    Rebase (P.join Q) B f where
  work := p.work.join q.work
  rob := p.rob.join q.rob
  send := q.send
  comm z := (p.comm _).trans (congrArg P.proj (q.comm z))
  rel I z z' := by
    refine (q.rel I z z').trans ?_
    erw [p.rel, q.comm, q.comm]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Q.loc h.2⟩, h.2⟩⟩
  onto z y h := by
    obtain ⟨w, h₁, h₂⟩ := p.onto z (Q.proj y) h
    obtain ⟨t, h₃, h₄⟩ := q.onto w y h₂
    exact ⟨t, (congrArg p.work.proj h₃).trans h₁, h₄⟩
  inj z z' h k := q.inj _ _ (p.inj _ _ h
    ((q.comm z).trans ((congrArg Q.proj k).trans (q.comm z').symm))) k
  base := congrArg₂ (· + ·) p.base q.base
  err := congrArg₂ (· + ·) q.err p.err
  see L a W z hz := by
    change W.Sees (((p.work.aux.pull q.work.loc + q.work.aux).scale a).read L) z ↔
      W.Sees (((P.aux.pull Q.loc + Q.aux).scale a).read L) (fun i w => q.send (z i w))
    rw [map_add, map_add, ← Test.pull_scale, ← Test.pull_scale]
    erw [Test.read_add, Test.read_pull, World.sees_sup,
        World.sees_comap (.of_forall fun _ => q.work.loc),
        Test.read_add, Test.read_pull, World.sees_sup,
        World.sees_comap (.of_forall fun _ => Q.loc),
        q.see L a W z hz,
        p.see L a W (fun i w => q.work.proj (z i w)) (hz.map (.of_forall fun _ => q.work.loc))]
    have he : (fun i w => p.send (q.work.proj (z i w))) =
        (fun i w => Q.proj (q.send (z i w))) := funext fun i => funext fun w => q.comm _
    erw [he]
    have hloc1 : W.Assigns (fun _ => (p.work.join q.work).env) z := hz
    have hloc2 : W.Assigns (fun _ => (P.join Q).env) (fun i w => q.send (z i w)) :=
      hz.map (.of_forall fun _ => q.loc)
    exact and_congr (and_congr (iff_of_true hloc1 hloc2) Iff.rfl) Iff.rfl

private theorem box_see_map {K X Z J S : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] [Finite Z] [Nonempty Z] [Fintype J] [Finite S]
    {A : Env X} {B : Env Z} {c : Cut} {g : X → J → 𝓞 K}
    (b : Module.Basis S ℤ (𝓞 K)) (hg : A.Typed c.I g) (r : J → ℝ) (ℓ H : ℝ)
    {f : Z → X} (hf : B.Local A f)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (W : World L.series)
    (z : W.Val (fun _ => Z × Fresh r ℓ S))
    (hz : W.Assigns (fun _ => ambient r ℓ B c S) z) :
    W.Sees ((tests b (hg.comp hf) r ℓ H).read L) z ↔
      W.Sees ((tests b hg r ℓ H).read L) (fun i w => (f (z i w).1, (z i w).2)) := by
  rw [Erdos137.Scalar.Frame.Cold.Shadow.see, Erdos137.Scalar.Frame.Cold.Shadow.see]
  have hl : (ambient r ℓ B c S).Local (ambient r ℓ A c S) (fun u => (f u.1, u.2)) :=
    fun _ _ _ h => ⟨hf h.1, h.2⟩
  exact and_congr (iff_of_true hz (hz.map (.of_forall fun _ => hl))) Iff.rfl

set_option maxHeartbeats 600000 in
def box {K X Z J S : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    [Finite Z] [Nonempty Z] [Fintype J] [Finite S]
    {A : Env X} {B : Env Z} {c : Cut} {g : X → J → 𝓞 K}
    (b : Module.Basis S ℤ (𝓞 K)) (hg : A.Typed c.I g) (r : J → ℝ) (ℓ : ℝ)
    {H R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (g x j) i : ℝ)| ≤ Real.exp (r j))
    {f : Z → X} (hf : B.Local A f) :
    Rebase (Shadow.Stage.box b hg r ℓ hH hR hℓ hr hub hx) B f where
  work := Shadow.Stage.box b (hg.comp hf) r ℓ hH hR hℓ hr hub (fun z => hx (f z))
  rob := Robust.box b (hg.comp hf) r ℓ hH hR hℓ hr hub (fun z => hx (f z))
  send w := (f w.1, w.2)
  comm _ := rfl
  rel _ _ _ := ⟨fun h => ⟨h.1, hf h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  onto z y h := ⟨(z, y.2), rfl, Prod.ext h rfl⟩
  inj _ _ h k := Prod.ext h (congrArg (@Prod.snd X (Fresh r ℓ S)) k)
  base := rfl
  err := rfl
  see L a W z hz := by
    change W.Sees (((tests b (hg.comp hf) r ℓ H).scale a).read L) z ↔
      W.Sees (((tests b hg r ℓ H).scale a).read L) (fun i w => (f (z i w).1, (z i w).2))
    rw [scaled, scaled]
    exact box_see_map b hg r ℓ (a * H) hf L W z hz

end Rebase

namespace Pullable

def start (K : Type) [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
    (A : Env X) : Pullable (Shadow.Stage.start K A) :=
  fun hf => Rebase.start K hf

def join {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    {A : Env X} {P : Shadow.Stage K A} {Q : Shadow.Stage K P.env}
    (hp : Pullable P) (hq : Pullable Q) : Pullable (P.join Q) :=
  fun hf => let p := hp hf; p.join (hq p.loc)

def box {K X J S : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    [Fintype J] [Finite S] {A : Env X} {c : Cut} {g : X → J → 𝓞 K}
    (b : Module.Basis S ℤ (𝓞 K)) (hg : A.Typed c.I g) (r : J → ℝ) (ℓ : ℝ)
    {H R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (g x j) i : ℝ)| ≤ Real.exp (r j)) :
    Pullable (Shadow.Stage.box b hg r ℓ hH hR hℓ hr hub hx) :=
  fun hf => Rebase.box b hg r ℓ hH hR hℓ hr hub hx hf

def run {K P S : Type} [Field K] [NumberField K] {n : ℕ} {e h ℓ : ℝ}
    {w : P → ℝ} {I : P → Fin n → Sector} [Finite S]
    (b : Module.Basis S ℤ (𝓞 K)) (hh : 0 ≤ h) (hs : 0 ≤ ℓ) :
    ∀ {d : ℕ} {T : Finset P} {J : Sector}
      {X : Type} [Finite X] [Nonempty X] {A : Env X} {x : P → X → Vec K n}
      (C : Circuit K P n e w I d T J)
      (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i)),
      Pullable (C.run b hh hs ht).work
  | _, _, _, X, _, _, A, x, .leaf l hw hi M, ht => start K A
  | d, _, _, X, _, _, A, x, .gate a he hd C D B, ht =>
    let Y := C.run b hh hs ht
    let Z := D.run b hh hs (through_typed ht Y.work)
    let f := Runtime.product a Y Z B
    Pullable.join (Pullable.join (run b hh hs C ht) (run b hh hs D (through_typed ht Y.work)))
      (Pullable.box b (Runtime.product_typed a Y Z B) (fun _ => radius b f) ℓ
        (Runtime.level_nonneg hh d) (radius_nonneg b f) hs (fun _ => radius_nonneg b f)
        (fun _ => le_rfl) (Shadow.fits b f))

end Pullable

/-- Type-level packaged fleet without `Exists.choose`. -/
structure PortableFleet {K X P S : Type} [Field K] [NumberField K] {n : ℕ}
    [Finite X] [Nonempty X] {Q : Type} (A : Env X)
    (x : Q → P → X → Vec K n) (e : ℝ) (H : Q → ℝ) (weight : P → ℝ)
    (I : P → Fin n → Sector) (d : ℕ) (T : Finset P) (J : Sector)
    [Fintype S] (b : Module.Basis S ℤ (𝓞 K)) (C : Q → Circuit K P n e weight I d T J)
    (s : Finset Q) (σ : ℝ) : Type 1 where
  fleet : Fleet A x e H weight I d T J s
  robust : Robust fleet.work
  verified : Verified fleet C
  portable : Carry.Portable fleet.work σ
  pullable : Pullable fleet.work
  err_le : ∀ {ℓ : ℝ} (Y : Q → P → ℝ), (∀ q, 0 ≤ H q) → 0 ≤ ℓ →
    (∀ q l, 0 ≤ Y q l) → (∀ q l t i, Within b (Y q l) (x q l t i)) →
    fleet.work.err ≤ ∑ q ∈ s, (gateCount (C q) : ℝ) *
      rate (Nat.card (Fin n × S)) (levelTop (H q) (d + T.card)) ((C q).width b (Y q) ℓ) ℓ
  out_bound : ∀ {ℓ : ℝ} (Y : Q → P → ℝ), (∀ q, 0 ≤ H q) → 0 ≤ ℓ →
    (∀ q l, 0 ≤ Y q l) → (∀ q l t i, Within b (Y q l) (x q l t i)) →
    ∀ q ∈ s, ∀ t i, Within b ((C q).width b (Y q) ℓ) (fleet.out q t i)

def singleCircuitFleet {K X P S : Type} [Field K] [NumberField K] {n d : ℕ}
    {e H ℓ : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    [Finite X] [Nonempty X] {A : Env X} {x : PUnit → P → X → Vec K n}
    [Fintype S] (b : Module.Basis S ℤ (𝓞 K))
    (C : Circuit K P n e weight I d T J)
    (ht : ∀ q l i, A.Typed (I l i) (fun y => x q l y i))
    (hh : 0 ≤ H) (hs : 0 ≤ ℓ) :
    Fleet A x e (fun _ : PUnit => H) weight I d T J univ where
  work := (C.run b hh hs (ht PUnit.unit)).work
  flat := by
    obtain ⟨p⟩ := (robust_run b hh hs C (ht PUnit.unit)).prod
    exact ⟨p.D, p.fin, p.ne, p.equiv, fun t => (p.proj t).symm⟩
  out _ := (C.run b hh hs (ht PUnit.unit)).out
  typed _ := (C.run b hh hs (ht PUnit.unit)).typed
  ok L W y α hy _ _ i := (C.run b hh hs (ht PUnit.unit)).ok L W y hy i

theorem singleCircuitFleet_robust {K X P S : Type} [Field K] [NumberField K] {n d : ℕ}
    {e H ℓ : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    [Finite X] [Nonempty X] {A : Env X} {x : PUnit → P → X → Vec K n}
    [Fintype S] (b : Module.Basis S ℤ (𝓞 K))
    (C : Circuit K P n e weight I d T J)
    (ht : ∀ q l i, A.Typed (I l i) (fun y => x q l y i))
    (hh : 0 ≤ H) (hs : 0 ≤ ℓ) :
    Robust (singleCircuitFleet b C ht hh hs).work :=
  robust_run b hh hs C (ht PUnit.unit)

theorem singleCircuitFleet_verified {K X P S : Type} [Field K] [NumberField K] {n d : ℕ}
    {e H ℓ : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    [Finite X] [Nonempty X] {A : Env X} {x : PUnit → P → X → Vec K n}
    [Fintype S] (b : Module.Basis S ℤ (𝓞 K))
    (C : Circuit K P n e weight I d T J)
    (ht : ∀ q l i, A.Typed (I l i) (fun y => x q l y i))
    (hh : 0 ≤ H) (hs : 0 ≤ ℓ) :
    Verified (singleCircuitFleet b C ht hh hs) (fun _ : PUnit => C) := by
  intro v κ L W z hz _ _
  exact realize b hh hs C (ht PUnit.unit) z hz

theorem singleCircuitFleet_portable {K X P S : Type} [Field K] [NumberField K] {n d : ℕ}
    {e H ℓ : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    [Finite X] [Nonempty X] {A : Env X} {x : PUnit → P → X → Vec K n}
    [Fintype S] (b : Module.Basis S ℤ (𝓞 K))
    (C : Circuit K P n e weight I d T J)
    (ht : ∀ q l i, A.Typed (I l i) (fun y => x q l y i))
    (hh : 0 ≤ H) (hs : 0 ≤ ℓ) {σ : ℝ} (hσ : 0 ≤ σ) (hH : σ ≤ H) :
    Carry.Portable (singleCircuitFleet b C ht hh hs).work σ :=
  Carry.Portable.run b ℓ hh hs hσ hH C (ht PUnit.unit)

def singleCircuitFleet_pullable {K X P S : Type} [Field K] [NumberField K] {n d : ℕ}
    {e H ℓ : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    [Finite X] [Nonempty X] {A : Env X} {x : PUnit → P → X → Vec K n}
    [Fintype S] (b : Module.Basis S ℤ (𝓞 K))
    (C : Circuit K P n e weight I d T J)
    (ht : ∀ q l i, A.Typed (I l i) (fun y => x q l y i))
    (hh : 0 ≤ H) (hs : 0 ≤ ℓ) :
    Pullable (singleCircuitFleet b C ht hh hs).work :=
  Pullable.run b hh hs C (ht PUnit.unit)

end PullableSection

/-! ## Section 4: Constructive `PiStep`, `stagePi`, and `fleetPi` -/

section FleetPiSection

structure PiStep {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} (P : ∀ q, Shadow.Stage K (A_q q)) (d : Finset Q') : Type 1 where
  work : Shadow.Stage K (Env.pi A_q)
  rob : Robust work
  send : work.Y → ∀ q, (P q).Y
  comm : ∀ z, ∀ q ∈ d, work.proj z q = (P q).proj (send z q)
  rel : ∀ I z z', work.env.rel I z z' ↔
    (Env.pi A_q).rel I (work.proj z) (work.proj z') ∧
      ∀ q ∈ d, (P q).env.rel I (send z q) (send z' q)
  onto : ∀ (x : ∀ q, X_q q) (u : ∀ q, (P q).Y),
    (∀ q ∈ d, x q = (P q).proj (u q)) →
    ∃ z, work.proj z = x ∧ ∀ q ∈ d, send z q = u q
  inj : ∀ z z', work.proj z = work.proj z' → (∀ q ∈ d, send z q = send z' q) → z = z'
  seen : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (a : ℝ)
    (W : World L.series) (z : W.Val (fun _ => work.Y)),
    W.Assigns (fun _ => work.env) z →
    (W.Sees ((work.aux.scale a).read L) z ↔
      ∀ q ∈ d, W.Sees (((P q).aux.scale a).read L) (fun i w => send (z i w) q))
  base : work.base = ∑ q ∈ d, (P q).base
  err : work.err = ∑ q ∈ d, (P q).err

namespace PiStep

def empty {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} (P : ∀ q, Shadow.Stage K (A_q q)) : PiStep P ∅ where
  work := Shadow.Stage.start K (Env.pi A_q)
  rob := Robust.start K (Env.pi A_q)
  send _ q := Classical.arbitrary ((P q).Y)
  comm _ _ hq := (notMem_empty _ hq).elim
  rel _ _ _ := ⟨fun h => ⟨h, fun _ hq => (notMem_empty _ hq).elim⟩, And.left⟩
  onto x _ _ := ⟨x, rfl, fun _ hq => (notMem_empty _ hq).elim⟩
  inj _ _ h _ := h
  seen L a W z hz := by
    change W.Sees (((0 : Test K (Env.pi A_q)).scale a).read L) z ↔ _
    rw [map_zero]
    erw [Test.read_zero, World.sees_bot]
    exact ⟨fun _ _ hq => (notMem_empty _ hq).elim, fun _ => hz⟩
  base := by simp [Shadow.Stage.start]
  err := by simp [Shadow.Stage.start]

def adjoin {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} {P : ∀ q, Shadow.Stage K (A_q q)} {d : Finset Q'}
    (r : PiStep P d) (q : Q') (hq : q ∉ d) (hpq : Pullable (P q)) :
    PiStep P (insert q d) :=
  let loc : r.work.env.Local (A_q q) (fun w => r.work.proj w q) :=
    fun _ _ _ he => (r.work.loc he) q
  let s := hpq loc
  let send (z : s.work.Y) : ∀ j, (P j).Y :=
    Function.update (r.send (s.work.proj z)) q (s.send z)
  have at_q (z : s.work.Y) : send z q = s.send z := Function.update_self ..
  have at_old {j : Q'} (hj : j ∈ d) (z : s.work.Y) :
      send z j = r.send (s.work.proj z) j :=
    Function.update_of_ne (ne_of_mem_of_not_mem hj hq) ..
  { work := r.work.join s.work
    rob := r.rob.join s.rob
    send := send
    comm := fun z j hj => by
      rcases mem_insert.mp hj with rfl | hj
      · erw [at_q]; exact s.comm z
      · erw [at_old hj]; exact r.comm _ _ hj
    rel := fun I z z' => by
      dsimp only [Shadow.Stage.join]
      erw [s.rel, r.rel]
      constructor
      · rintro ⟨⟨hx, hy⟩, hq'⟩
        refine ⟨hx, fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl | hj
        · erw [at_q, at_q]; exact hq'
        · erw [at_old hj, at_old hj]; exact hy j hj
      · rintro ⟨hx, hy⟩
        refine ⟨⟨hx, fun j hj => ?_⟩, ?_⟩
        · have := hy j (mem_insert_of_mem hj); erw [at_old hj, at_old hj] at this; exact this
        · have := hy q (mem_insert_self q d); erw [at_q, at_q] at this; exact this
    onto := fun x u hx => by
      obtain ⟨y, hy, hu⟩ := r.onto x u (fun j hj => hx j (mem_insert_of_mem hj))
      obtain ⟨z, hz, hv⟩ := s.onto y (u q) ((congrFun hy q).trans (hx q (mem_insert_self q d)))
      refine ⟨z, (congrArg r.work.proj hz).trans hy, fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact (at_q z).trans hv
      · rw [at_old hj, hz]; exact hu j hj
    inj := fun z z' hx hy =>
      s.inj z z' (r.inj (s.work.proj z) (s.work.proj z') hx fun j hj => by
        have h1 := at_old hj z
        have h2 := at_old hj z'
        have h3 := hy j (mem_insert_of_mem hj)
        exact h1.symm.trans (h3.trans h2))
        ((at_q z).symm.trans ((hy q (mem_insert_self q d)).trans (at_q z')))
    seen := fun L a W z hz => by
      change W.Sees (((r.work.aux.pull s.work.loc + s.work.aux).scale a).read L) z ↔
        ∀ j ∈ insert q d, W.Sees (((P j).aux.scale a).read L) (fun i w => send (z i w) j)
      rw [map_add, ← Test.pull_scale]
      erw [Test.read_add, Test.read_pull, World.sees_sup,
          World.sees_comap (.of_forall fun _ => s.work.loc),
          and_iff_right hz,
          r.seen L a W (fun i w => s.work.proj (z i w)) (hz.map (.of_forall fun _ => s.work.loc)),
          s.see L a W z hz]
      constructor
      · intro ⟨h1, h2⟩ j hj
        rcases mem_insert.mp hj with hjq | hj
        · subst hjq
          have hfn : (fun i w => send (z i w) j) = (fun i w => s.send (z i w)) :=
            funext fun i => funext fun w => at_q (z i w)
          erw [hfn]
          exact h2
        · have hfn : (fun i w => send (z i w) j) = (fun i w => r.send (s.work.proj (z i w)) j) :=
            funext fun i => funext fun w => at_old hj (z i w)
          erw [hfn]
          exact h1 j hj
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have hfn : (fun i w => r.send (s.work.proj (z i w)) j) = (fun i w => send (z i w) j) :=
            funext fun i => funext fun w => (at_old hj (z i w)).symm
          erw [hfn]
          exact h j (mem_insert_of_mem hj)
        · have hfn : (fun i w => s.send (z i w)) = (fun i w => send (z i w) q) :=
            funext fun i => funext fun w => (at_q (z i w)).symm
          erw [hfn]
          exact h q (mem_insert_self q d)
    base := by
      rw [sum_insert hq, add_comm (P q).base]
      exact congrArg₂ (· + ·) r.base s.base
    err := by
      rw [sum_insert hq]
      exact congrArg₂ (· + ·) s.err r.err }

def prefFin {Q' : Type} [Fintype Q'] (e : Q' ≃ Fin (Fintype.card Q')) (k : ℕ) : Finset Q' :=
  Finset.univ.filter fun q => (e q).val < k

theorem prefFin_zero {Q' : Type} [Fintype Q'] (e : Q' ≃ Fin (Fintype.card Q')) :
    prefFin e 0 = ∅ := by
  ext q; simp [prefFin]

theorem prefFin_univ {Q' : Type} [Fintype Q'] (e : Q' ≃ Fin (Fintype.card Q')) :
    prefFin e (Fintype.card Q') = univ := by
  ext q; simp [prefFin]

theorem prefFin_succ {Q' : Type} [Fintype Q'] (e : Q' ≃ Fin (Fintype.card Q'))
    {k : ℕ} (hk : k < Fintype.card Q') :
    prefFin e (k + 1) = insert (e.symm ⟨k, hk⟩) (prefFin e k) ∧
      e.symm ⟨k, hk⟩ ∉ prefFin e k := by
  constructor
  · ext q
    simp only [prefFin, mem_filter, mem_univ, true_and, mem_insert, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · left; exact (Equiv.eq_symm_apply e).mpr (Fin.ext h)
    · rintro (rfl | h)
      · right; simp
      · left; exact h
  · simp [prefFin]

def ofNat {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} (P : ∀ q, Shadow.Stage K (A_q q))
    (hp : ∀ q, Pullable (P q)) (e : Q' ≃ Fin (Fintype.card Q'))
    (k : ℕ) (hk : k ≤ Fintype.card Q') : PiStep P (prefFin e k) := by
  induction k with
  | zero =>
    rw [prefFin_zero e]
    exact empty P
  | succ k ih =>
    have hk' : k < Fintype.card Q' := hk
    obtain ⟨heq, hnot⟩ := prefFin_succ e hk'
    rw [heq]
    exact adjoin (ih hk'.le) (e.symm ⟨k, hk'⟩) hnot (hp _)

def all {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} (P : ∀ q, Shadow.Stage K (A_q q))
    (hp : ∀ q, Pullable (P q)) : PiStep P univ :=
  let e := Fintype.equivFin Q'
  cast (congrArg (PiStep P) (prefFin_univ e)) (ofNat P hp e (Fintype.card Q') le_rfl)

theorem bijective {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} {P : ∀ q, Shadow.Stage K (A_q q)}
    (r : PiStep P univ) : Function.Bijective r.send := by
  constructor
  · intro z z' h
    refine r.inj z z' (funext fun q => ?_) (fun q _ => congrFun h q)
    rw [r.comm z q (mem_univ q), r.comm z' q (mem_univ q), h]
  · intro u
    obtain ⟨z, _, hz⟩ := r.onto (fun j => (P j).proj (u j)) u (fun _ _ => rfl)
    exact ⟨z, funext fun q => hz q (mem_univ q)⟩

def equiv {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} {P : ∀ q, Shadow.Stage K (A_q q)}
    (r : PiStep P univ) : r.work.Y ≃ ∀ q, (P q).Y :=
  Equiv.ofBijective _ r.bijective

theorem iso {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} {P : ∀ q, Shadow.Stage K (A_q q)}
    (r : PiStep P univ) : r.work.env.IsIso (Env.pi fun q => (P q).env) r.equiv := by
  intro I z z'
  rw [r.rel]
  constructor
  · exact fun h q => h.2 q (mem_univ q)
  · intro h
    refine ⟨fun q => ?_, fun q _ => h q⟩
    rw [r.comm z q (mem_univ q), r.comm z' q (mem_univ q)]
    exact (P q).loc (h q)

end PiStep

private theorem stagePi_proj_eq {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} {P : ∀ q, Shadow.Stage K (A_q q)} (r : PiStep P univ)
    (y : ∀ q, (P q).Y) :
    (fun q => (P q).proj (y q)) = r.work.proj (r.equiv.symm y) := by
  funext q
  rw [r.comm (r.equiv.symm y) q (mem_univ q)]
  change (P q).proj (y q) = (P q).proj ((r.equiv (r.equiv.symm y)) q)
  rw [r.equiv.apply_symm_apply]

private theorem stagePi_aux_eq {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} {P : ∀ q, Shadow.Stage K (A_q q)} (r : PiStep P univ)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (a : ℝ) :
    ((testPi fun q => (P q).aux).scale a).read L =
      ((r.work.aux.scale a).read L).comap (fun _ => r.equiv.symm) := by
  refine Read.ext fun W z hz => ?_
  rw [testPi_scale, sees_testPi]
  have hloc := (PiStep.iso r).symm.local
  rw [World.sees_comap (.of_forall fun _ => hloc), and_iff_right hz,
      r.seen L a W (fun i w => r.equiv.symm (z i w)) (hz.map (.of_forall fun _ => hloc))]
  have hsend : ∀ q, (fun i w => r.send (r.equiv.symm (z i w)) q) = (fun i w => z i w q) := by
    intro q
    funext i w
    exact congrFun (r.equiv.apply_symm_apply (z i w)) q
  simp only [hsend, mem_univ, forall_true_left]

@[reducible] def stagePi {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} (P : ∀ q, Shadow.Stage K (A_q q))
    (hp : ∀ q, Pullable (P q)) : Shadow.Stage K (Env.pi A_q) :=
  let r := PiStep.all P hp
  stageRelabel r.work (Env.pi fun q => (P q).env) (fun y q => (P q).proj (y q))
    (testPi fun q => (P q).aux) (testPi_taps (fun q => (P q).aux) (fun q => (P q).taps))
    (∑ q, (P q).base) (∑ q, (P q).err)
    r.equiv.symm (PiStep.iso r).symm (stagePi_proj_eq r) r.base.symm r.err.symm (stagePi_aux_eq r)

theorem stagePi_robust {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} (P : ∀ q, Shadow.Stage K (A_q q))
    (hp : ∀ q, Pullable (P q)) : Robust (stagePi P hp) :=
  robustRelabel (PiStep.all P hp).rob (PiStep.iso (PiStep.all P hp)).symm
    (stagePi_proj_eq (PiStep.all P hp)) (PiStep.all P hp).base.symm
    (PiStep.all P hp).err.symm (stagePi_aux_eq (PiStep.all P hp))

theorem stagePi_flat {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} (P : ∀ q, Shadow.Stage K (A_q q))
    (hp : ∀ q, Pullable (P q)) : (stagePi P hp).Flat := by
  obtain ⟨p⟩ := (stagePi_robust P hp).prod
  exact ⟨p.D, p.fin, p.ne, p.equiv, fun t => (p.proj t).symm⟩

@[reducible] def fleetPi {K Q' P : Type} [Field K] [NumberField K] [Fintype Q'] {n : ℕ}
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} {x_q : ∀ q, P → X_q q → Vec K n}
    {e : ℝ} {H_q : Q' → ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {d : ℕ} {T : Finset P} {J : Sector}
    (F : ∀ q, Fleet (A_q q) (fun _ : PUnit => x_q q) e (fun _ : PUnit => H_q q) weight I d T J univ)
    (hp : ∀ q, Pullable (F q).work) :
    Fleet (Env.pi A_q) (fun q l y i => x_q q l (y q) i) e H_q weight I d T J univ where
  work := stagePi (fun q => (F q).work) hp
  flat := stagePi_flat (fun q => (F q).work) hp
  out q y := (F q).out PUnit.unit (y q)
  typed q := ((F q).typed PUnit.unit).comp (localPi (fun j => (F j).work.env) q)
  ok L W y α hy q _ i := by
    change W.Sees (((testPi fun j => (F j).work.aux).scale α).read L) y at hy
    rw [testPi_scale, sees_testPi] at hy
    exact (F q).ok L W (fun a w => y a w q) (hy q) PUnit.unit (mem_univ _) i

theorem fleetPi_robust {K Q' P : Type} [Field K] [NumberField K] [Fintype Q'] {n : ℕ}
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} {x_q : ∀ q, P → X_q q → Vec K n}
    {e : ℝ} {H_q : Q' → ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {d : ℕ} {T : Finset P} {J : Sector}
    (F : ∀ q, Fleet (A_q q) (fun _ : PUnit => x_q q) e (fun _ : PUnit => H_q q) weight I d T J univ)
    (hp : ∀ q, Pullable (F q).work) :
    Robust (fleetPi F hp).work :=
  stagePi_robust (fun q => (F q).work) hp

theorem fleetPi_verified {K Q' P : Type} [Field K] [NumberField K] [Fintype Q'] {n : ℕ}
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} {x_q : ∀ q, P → X_q q → Vec K n}
    {e : ℝ} {H_q : Q' → ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {d : ℕ} {T : Finset P} {J : Sector}
    (F : ∀ q, Fleet (A_q q) (fun _ : PUnit => x_q q) e (fun _ : PUnit => H_q q) weight I d T J univ)
    (hp : ∀ q, Pullable (F q).work)
    (C : Q' → Circuit K P n e weight I d T J)
    (hv : ∀ q, Verified (F q) (fun _ : PUnit => C q)) :
    Verified (fleetPi F hp) C := by
  intro v κ L W z hz q _
  change W.Sees (((testPi fun j => (F j).work.aux).scale 1).read L) z at hz
  rw [testPi_scale, sees_testPi] at hz
  exact hv q L W (fun a w => z a w q) (hz q) PUnit.unit (mem_univ _)

theorem fleetPi_aux_fee {K Q' P : Type} [Field K] [NumberField K] [Fintype Q'] {n : ℕ}
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} {x_q : ∀ q, P → X_q q → Vec K n}
    {e : ℝ} {H_q : Q' → ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {d : ℕ} {T : Finset P} {J : Sector}
    (F : ∀ q, Fleet (A_q q) (fun _ : PUnit => x_q q) e (fun _ : PUnit => H_q q) weight I d T J univ)
    (hp : ∀ q, Pullable (F q).work) :
    (fleetPi F hp).work.aux.fee = 0 :=
  (fleetPi F hp).work.taps.fee

theorem fleetPi_twins {K Q' P : Type} [Field K] [NumberField K] [Fintype Q'] {n : ℕ}
    {X_q Y_q : Q' → Type}
    [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    [∀ q, Finite (Y_q q)] [∀ q, Nonempty (Y_q q)]
    {A_q : ∀ q, Env (X_q q)} {B_q : ∀ q, Env (Y_q q)}
    {x_q : ∀ q, P → X_q q → Vec K n}
    {y_q : ∀ q, P → X_q q × Y_q q → Vec K n}
    {e h : ℝ} {H_q : Q' → ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {d : ℕ} {T : Finset P} {J : Sector}
    (F : ∀ q, Fleet (A_q q) (fun _ : PUnit => x_q q) e (fun _ : PUnit => H_q q) weight I d T J univ)
    (hpF : ∀ q, Pullable (F q).work)
    (G : ∀ q, Fleet ((A_q q).prod (B_q q)) (fun _ : PUnit => y_q q) e (fun _ : PUnit => H_q q) weight I d T J univ)
    (hpG : ∀ q, Pullable (G q).work)
    (C : Q' → Circuit K P n e weight I d T J)
    (hvF : ∀ q, Verified (F q) (fun _ : PUnit => C q))
    (hvG : ∀ q, Verified (G q) (fun _ : PUnit => C q))
    (htF : ∀ q l i, (A_q q).Typed (I l i) (fun z => x_q q l z i))
    (htG : ∀ q l i, ((A_q q).prod (B_q q)).Typed (I l i) (fun z => y_q q l z i))
    (hpos : ∀ q, 0 ≤ H_q q)
    (hhigh : ∀ q, h ≤ levelTop (H_q q) d) :
    Twins (fleetPi F hpF)
      (fleetRelabelProj (fleetPi G hpG) (piProdEquiv X_q Y_q).symm
        (isIso_prodPi A_q B_q)) C h where
  old := fleetPi_robust F hpF
  fresh := robustRelabelProj (fleetPi_robust G hpG) _ (isIso_prodPi A_q B_q)
  v₁ := fleetPi_verified F hpF C hvF
  v₂ := verifiedRelabelProj (fleetPi_verified G hpG C hvG) _ (isIso_prodPi A_q B_q)
  typed₁ q l i := (htF q l i).comp (localPi A_q q)
  typed₂ q l i := (htG q l i).comp fun _ _ _ h' => ⟨h'.1 q, h'.2 q⟩
  pos := hpos
  high := hhigh

end FleetPiSection

/-! ## Section 5: Deterministic `Tape` Fleet, Slice `Env.pi` Transition, `Comparison`, and `Upper` -/

section UniformPiPlanSection

open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration
open Erdos137.Calibration.Edge
open Erdos137.Calibration.Edge.Joint

def Pullable.cast {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
    {A : Env X} {P Q : Shadow.Stage K A} (h : P = Q) (hp : Pullable P) : Pullable Q := by
  subst h; exact hp

theorem test_pull_pull {K X Y Z : Type} [Field K] [NumberField K]
    {A : Env X} {B : Env Y} {C : Env Z}
    {f : Y → X} {g : Z → Y} (hf : B.Local A f) (hg : C.Local B g) (t : Test K A) :
    (t.pull hf).pull hg = t.pull (hf.comp hg) := by
  induction t using Test.induct with
  | zero => simp
  | run c h =>
    rw [Test.pull_run, Test.pull_run, Test.pull_run]
    cases c with
    | tap x => simp [Cmd.pull, Tap.pull, Function.comp_assoc]
    | win w D => simp [Cmd.pull, Win.pull, Function.comp_assoc]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem test_pull_congr {K X Y : Type} [Field K] [NumberField K]
    {A : Env X} {B : Env Y} {f₁ f₂ : Y → X}
    (hf₁ : B.Local A f₁) (hf₂ : B.Local A f₂) (heq : f₁ = f₂) (t : Test K A) :
    t.pull hf₁ = t.pull hf₂ := by
  subst heq; rfl

theorem expect_pi_coord {Q' : Type} [Fintype Q']
    {X : Q' → Type} [∀ q, Fintype (X q)] [∀ q, Nonempty (X q)]
    (q₀ : Q') (g : X q₀ → ℝ) :
    (𝔼 x : (∀ q, X q), g (x q₀)) = 𝔼 y : X q₀, g y := by
  let e := (Equiv.piSplitAt q₀ X).symm
  have hsum : (∑ x : (∀ q, X q), g (x q₀)) =
      (Fintype.card (∀ q : {q // q ≠ q₀}, X q.1) : ℝ) * ∑ y : X q₀, g y := by
    rw [← Fintype.sum_equiv e (fun p => g p.1) (fun x => g (x q₀)) fun p => by
      simp [e]]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card (∀ q, X q) : ℝ) =
      (Fintype.card (∀ q : {q // q ≠ q₀}, X q.1) : ℝ) * (Fintype.card (X q₀) : ℝ) := by
    rw [← Fintype.card_congr e, Fintype.card_prod]
    push_cast
    ring
  have hrest_pos : (0 : ℝ) < Fintype.card (∀ q : {q // q ≠ q₀}, X q.1) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum, hcard]
  field_simp [hrest_pos.ne']

theorem expect_pi_coord_finite {Q' : Type} [Fintype Q']
    {X : Q' → Type} [∀ q, Finite (X q)] [∀ q, Nonempty (X q)]
    (q₀ : Q') (g : X q₀ → ℝ) :
    (letI := Fintype.ofFinite (∀ q, X q); 𝔼 x : (∀ q, X q), g (x q₀)) =
      (letI := Fintype.ofFinite (X q₀); 𝔼 y : X q₀, g y) := by
  letI : ∀ q, Fintype (X q) := fun q => Fintype.ofFinite (X q)
  have h := expect_pi_coord q₀ g
  convert h

set_option maxHeartbeats 600000 in
theorem read_testPi_ub {K Q' : Type} [Field K] [NumberField K] [Fintype Q']
    {X_q : Q' → Type} [∀ q, Finite (X_q q)] [∀ q, Nonempty (X_q q)]
    {A_q : ∀ q, Env (X_q q)} {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    (t : ∀ q, Test K (A_q q)) (f : Q' → ℝ)
    (ht : ∀ q, ((t q).read L).UB ⊥ (Asymptotic.const L.U (f q))) :
    ((testPi t).read L).UB ⊥ (Asymptotic.const L.U (∑ q, f q)) := by
  have hbot : (⊥ : Read L.series (fun _ => Env.pi A_q)).UB ⊥ (Asymptotic.const L.U 0) := by
    simpa only [Finset.sup_empty, Finset.sum_empty, map_zero] using
      (Read.ub_finset_sup (d := (∅ : Finset Q'))
        (R := fun _ => (⊥ : Read L.series (fun _ => Env.pi A_q)))
        (S := fun _ => (⊥ : Read L.series (fun _ => Env.pi A_q)))
        (e := fun _ => (0 : Asymptotic L.U))
        (fun _ h => absurd h (Finset.notMem_empty _)))
  have h : ∀ s : Finset Q', ((∑ q ∈ s, (t q).pull (localPi A_q q)).read L).UB ⊥
      (Asymptotic.const L.U (∑ q ∈ s, f q)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Test.read_zero]
      exact hbot
    | @insert q s hq ih =>
      rw [Finset.sum_insert hq, Finset.sum_insert hq, Test.read_add, Test.read_pull, map_add]
      have hq' := (ht q).comap (.of_forall fun _ => localPi A_q q)
      rw [Read.comap_bot (.of_forall fun _ => localPi A_q q)] at hq'
      have hs := hq'.sup ih
      rwa [sup_idem] at hs
  exact h Finset.univ

/-- Deterministic single-coordinate (`Q = PUnit`) `Fleet` over a `Tape`, built without `.choose`. -/
def detTapeFleet {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    Fleet u.A (fun (_ : PUnit.{1}) l x i => u.f (p PUnit.unit l i) x)
      e (fun _ => H₀) weight I d T J univ :=
  let ht := Alphabet.typedBefore S u.f u.typed (fun _ => p PUnit.unit) (fun _ => hs PUnit.unit) PUnit.unit
  let R := (F.D PUnit.unit).run F.b (F.pos PUnit.unit) F.slack ht
  let st₀ := Shadow.Stage.start K u.A
  { work := st₀.join R.work
    flat := by
      obtain ⟨p_f⟩ := ((Robust.start K u.A).join
        (robust_run F.b (F.pos PUnit.unit) F.slack (F.D PUnit.unit) ht)).prod
      exact ⟨p_f.D, p_f.fin, p_f.ne, p_f.equiv, fun z => (p_f.proj z).symm⟩
    out _ := R.out
    typed _ := R.typed
    ok := fun {v κ} L W y α hy q _ i => by
      change W.Sees (((st₀.join R.work).aux.scale α).read L) y at hy
      have haux : ((st₀.join R.work).aux.scale α).read L = (R.work.aux.scale α).read L := by
        change (((((0 : Test K u.A).pull R.work.loc) + R.work.aux).scale α).read L) = _
        rw [map_zero, zero_add]
      rw [haux] at hy
      exact R.ok L W y hy i }

theorem detTapeFleet_robust {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    Robust (detTapeFleet u F hs).work :=
  (Robust.start K u.A).join
    (robust_run F.b (F.pos PUnit.unit) F.slack (F.D PUnit.unit)
      (Alphabet.typedBefore S u.f u.typed (fun _ => p PUnit.unit) (fun _ => hs PUnit.unit) PUnit.unit))

theorem detTapeFleet_verified {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    Verified (detTapeFleet u F hs) F.D := by
  intro v κ L W z hz q _
  let st₀ := Shadow.Stage.start K u.A
  let ht := Alphabet.typedBefore S u.f u.typed (fun _ => p PUnit.unit) (fun _ => hs PUnit.unit) PUnit.unit
  let R := (F.D PUnit.unit).run F.b (F.pos PUnit.unit) F.slack ht
  have haux : ((st₀.join R.work).aux.scale 1).read L = (R.work.aux.scale 1).read L := by
    change (((((0 : Test K u.A).pull R.work.loc) + R.work.aux).scale 1).read L) = _
    rw [map_zero, zero_add]
  change W.Sees (((st₀.join R.work).aux.scale 1).read L) z at hz
  rw [haux] at hz
  cases q
  exact realize F.b (F.pos PUnit.unit) F.slack (F.D PUnit.unit) ht z hz

def detTapeFleet_pullable {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    Pullable (detTapeFleet u F hs).work :=
  Pullable.join (Pullable.start K u.A)
    (Pullable.run F.b (F.pos PUnit.unit) F.slack (F.D PUnit.unit)
      (Alphabet.typedBefore S u.f u.typed (fun _ => p PUnit.unit) (fun _ => hs PUnit.unit) PUnit.unit))

theorem detTapeFleet_err_le {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    (detTapeFleet u F hs).work.err ≤ F.allowance (Alphabet.before u.f p) := by
  let ht := Alphabet.typedBefore S u.f u.typed (fun _ => p PUnit.unit) (fun _ => hs PUnit.unit) PUnit.unit
  have hb := (F.D PUnit.unit).error_bound F.b (F.pos PUnit.unit) F.slack
    (fun l => Shadow.radius_nonneg F.b (Alphabet.before u.f p PUnit.unit l))
    ht (fun l tr => Shadow.fits F.b (Alphabet.before u.f p PUnit.unit l) tr) le_rfl le_rfl
  change ((F.D PUnit.unit).run F.b (F.pos PUnit.unit) F.slack ht).work.err +
      (Shadow.Stage.start K u.A).err ≤ _
  have huniv : (Finset.univ : Finset PUnit.{1}) = {PUnit.unit} := by
    ext x; cases x; simp
  rw [show (Shadow.Stage.start K u.A).err = 0 from rfl, add_zero, Factory.allowance, huniv,
    Finset.sum_singleton]
  simpa only [Factory.size, Fintype.card_unique, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] using hb

theorem detTapeFleet_aux_fee {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    (detTapeFleet u F hs).work.aux.fee = 0 :=
  (detTapeFleet u F hs).work.taps.fee

theorem detTapeFleet_out_within {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)
    {Y : P → ℝ} (hY : ∀ l, 0 ≤ Y l)
    (hy : ∀ l x i, Within F.b (Y l) (u.f (p PUnit.unit l i) x))
    (y : (detTapeFleet u F hs).work.Y) (i : Fin b) :
    Within F.b ((F.D PUnit.unit).width F.b Y F.ℓ)
      ((detTapeFleet u F hs).out PUnit.unit y i) :=
  (F.D PUnit.unit).output_bound F.b (F.pos PUnit.unit) F.slack hY
    (Alphabet.typedBefore S u.f u.typed (fun _ => p PUnit.unit) (fun _ => hs PUnit.unit) PUnit.unit)
    hy y i

theorem within_norm_le {K Z : Type} [Field K] [NumberField K] [Fintype Z]
    (b : Module.Basis Z ℤ (𝓞 K)) {w : ℝ} {x : 𝓞 K} (hx : Within b w x)
    (τ : K →+* ℂ) :
    ‖τ (x : K)‖ ≤ (∑ i : Z, ‖τ ((b i : 𝓞 K) : K)‖) * Real.exp w := by
  have hsum : x = ∑ i : Z, (b.equivFun x i : ℤ) • b i := by
    simpa [Finsupp.linearCombination_apply] using (b.sum_equivFun x).symm
  have hxK : (x : K) = ∑ i : Z, ((b.equivFun x i : ℤ) : K) * ((b i : 𝓞 K) : K) := by
    conv_lhs => rw [hsum]
    simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast]
  rw [hxK, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg (τ ((b i : 𝓞 K) : K)))

/-- Deterministic single-coordinate `Tape` bounds without `Factory.run`. -/
theorem det_cap_bound {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ h E : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)
    {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ) [M.WindowLaws]
    (hm : ∀ i, h ≤ u.top i)
    (hc : (u.leaves M h).UB ⊥ (Asymptotic.const M.U (h * E))) :
    let V := detTapeFleet u F hs
    let U := page V u.marks (Alphabet.capacity S u.key u.bands u.top)
    (extendRead V.work (u.marks.read M ⊔ u.leaves M h)).UB ⊥
      (Asymptotic.const M.U (U.base + u.allowance F p + h * (E - u.length))) := by
  let V := detTapeFleet u F hs
  have h₁ := (u.reduced M hm hc).comap (.of_forall fun _ => V.work.loc)
  have h₂ := (detTapeFleet_robust u F hs).high M
  have hb := h₁.sup h₂
  rw [Read.comap_bot (.of_forall fun _ => V.work.loc), sup_bot_eq, ← map_add] at hb
  refine hb.weaken (Asymptotic.const_le.mpr ?_)
  change _ + (V.work.base + V.work.err) ≤
    V.work.base + Alphabet.capacity S u.key u.bands u.top + u.allowance F p + h * (E - u.length)
  have herr := detTapeFleet_err_le u F hs
  unfold Tape.allowance
  linarith only [herr]

theorem det_low_bound {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)
    {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ) [M.WindowLaws]
    (hm : ∀ i, 0 ≤ u.top i) :
    let V := detTapeFleet u F hs
    let U := page V u.marks (Alphabet.capacity S u.key u.bands u.top)
    (U.marker.read M).UB ⊥ (Asymptotic.const M.U (U.base + u.allowance F p)) := by
  have hb := det_cap_bound u F hs M hm (u.leaves_bound M le_rfl)
  simp only [zero_mul, add_zero] at hb
  let V := detTapeFleet u F hs
  change ((u.marks.pull V.work.loc + V.work.aux).read M).UB _ _
  rw [Test.read_add, Test.read_pull]
  refine hb.mono (sup_le_sup ?_ le_rfl) le_rfl
  rw [Read.comap_sup (.of_forall fun _ => V.work.loc)]
  exact le_sup_left

theorem det_high_bound {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ h E : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)
    {v : FinPlace K} {κ : ℝ} (M : ScaledModel v κ) [M.WindowLaws]
    (hh : 0 ≤ h) (hm : ∀ i, h ≤ u.top i)
    (hc : (u.leaves M h).UB ⊥ (Asymptotic.const M.U (h * E)))
    (hu : h ≤ levelTop H₀ d)
    {R : Type} [Fintype R] (r : R → Query K (PUnit.{1} → Shadow.Vec K b) J)
    (hr : ∀ j, (r j).t ≤ h) :
    let V := detTapeFleet u F hs
    (((u.marks.pull V.work.loc + V.work.aux) + outputs r (vector_typed V)).read M).UB ⊥
      (Asymptotic.const M.U
        (V.work.base + Alphabet.capacity S u.key u.bands u.top + u.allowance F p + h * (E - u.length))) := by
  let V := detTapeFleet u F hs
  refine (det_cap_bound u F hs M hm hc).mono ?_ le_rfl
  change ((u.marks.pull V.work.loc + V.work.aux + outputs r (vector_typed V)).read M) ≤ _
  rw [Test.read_add, Test.read_add, Test.read_pull]
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hrd, ha⟩ := World.sees_sup.mp hz
  obtain ⟨hz₀, hmk⟩ := (World.sees_comap (.of_forall fun _ => V.work.loc)).mp hrd
  obtain ⟨hm', hl⟩ := World.sees_sup.mp hmk
  refine World.sees_sup.mpr ⟨World.sees_sup.mpr
    ⟨(World.sees_comap (.of_forall fun _ => V.work.loc)).mpr ⟨hz₀, hm'⟩, ha⟩,
    (read_outputs r (vector_typed V) hz₀).mpr ?_⟩
  have hv : W.At (up h) (fun i w => vector V (z i w)) := by
    refine World.at_pi.mpr fun q => term_depth hh hu
      (detTapeFleet_verified u F hs M W z (by rw [Test.scale_one]; exact ha) q (mem_univ q)) ?_
    intro l _
    exact World.at_pi.mpr fun k => u.leaves_at hl (p q l k)
  intro j
  exact World.hasTapMod_of_at
    ((hz₀.typed (.of_forall fun _ => vector_typed V)).map (fun _ => (r j).g) |>.mono (r j).narrow)
    (hz₀.zero.map (fun _ x => (r j).g (vector V x))) (hv.map (fun _ => (r j).g))
    (fun _ _ => by simpa using hr j)

/-- Uncurrying equivalence on dependent `Pi` over `ι₁ × ι₂`. -/
def piCurryEquiv {ι₁ ι₂ : Type} (α : ι₁ → ι₂ → Type) :
    (∀ p : ι₁ × ι₂, α p.1 p.2) ≃ (∀ i₁ : ι₁, ∀ i₂ : ι₂, α i₁ i₂) where
  toFun f i₁ i₂ := f (i₁, i₂)
  invFun g p := g p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem isIso_piCurry {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {α : ι₁ → ι₂ → Type}
    (E : ∀ i₁ i₂, Env (α i₁ i₂)) :
    (Env.pi fun p : ι₁ × ι₂ => E p.1 p.2).IsIso
      (Env.pi fun i₁ : ι₁ => Env.pi fun i₂ : ι₂ => E i₁ i₂)
      (piCurryEquiv α) := by
  intro I x y
  exact ⟨fun h i₁ i₂ => h (i₁, i₂), fun h p => h p.1 p.2⟩

/-- Uncurrying equivalence on dependent `Pi` over `Σ i₁, ι₂ i₁`. -/
def sigmaCurryEquiv {ι₁ : Type} {ι₂ : ι₁ → Type} (α : (Σ i₁, ι₂ i₁) → Type) :
    (∀ s : Σ i₁, ι₂ i₁, α s) ≃ (∀ i₁ : ι₁, ∀ i₂ : ι₂ i₁, α ⟨i₁, i₂⟩) where
  toFun f i₁ i₂ := f ⟨i₁, i₂⟩
  invFun g s := g s.1 s.2
  left_inv _ := rfl
  right_inv _ := rfl

@[reducible] def sliceFleet {K Q' ι₀ P Z : Type} [Field K] [NumberField K] [Fintype Q']
    [Fintype ι₀] [Fintype Z] {S₀ : ι₀ → Sector} {t_top e H₀ : ℝ} {b d : ℕ}
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Q' → Tape K ι₀ S₀ t_top)
    (F₀ : Q' → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i) :=
  fleetPi (A_q := fun w => (u w).A)
    (x_q := fun w l x i => (u w).f (p₀ PUnit.unit l i) x)
    (H_q := fun _ => H₀)
    (fun w => detTapeFleet (u w) (F₀ w) hs₀)
    (fun w => detTapeFleet_pullable (u w) (F₀ w) hs₀)

@[reducible] def slicePage {K Q' ι₀ P Z : Type} [Field K] [NumberField K] [Fintype Q']
    [Fintype ι₀] [Fintype Z] {S₀ : ι₀ → Sector} {t_top e H₀ : ℝ} {b d : ℕ}
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Q' → Tape K ι₀ S₀ t_top)
    (F₀ : Q' → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i) : Page K Q' b J :=
  page (sliceFleet u F₀ hs₀) (testPi fun w => (u w).marks)
    (∑ w, Alphabet.capacity S₀ (u w).key (u w).bands (u w).top)

set_option maxHeartbeats 2400000 in
theorem slice_append_net_le {K Q' ι₀ P Z R : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [Profiles] [Fintype Q'] [Nonempty Q'] [Fintype ι₀] [Fintype Z] [Fintype R]
    {S₀ : ι₀ → Sector} {t_top e H₀ h_t : ℝ} {b d : ℕ} [NeZero b]
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Q' → Tape K ι₀ S₀ t_top) (a : Pass K ι₀ p₀ t_top)
    (F₀ : Q' → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (B : WindowPrice.System K) (r : R → Query K (Q' → Shadow.Vec K b) J)
    (ht₀ : 0 ≤ t_top) (hu : h_t ≤ levelTop H₀ d)
    (hv : ∀ l ∈ T, ∀ k, weight l = 1 / (2 : ℝ) ^ k → levelTop H₀ k ≤ t_top)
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
  let F_sl : Fleet A_sl (Alphabet.before f_sl p_sl) e (fun _ => H₀)
      weight I d T J univ :=
    sliceFleet u F₀ hs₀
  let G_sl : Fleet (A_sl.prod (Alphabet.alphabet s_sl S_sl)) (Alphabet.after s_sl f_sl p_sl)
      e (fun _ => H₀) weight I d T J univ :=
    fleetRelabelProj (sliceFleet (fun w => Output.append (u w) a) F₀ hs₀) e_after.symm iso_after.symm
  have htw : Twins F_sl G_sl (fun w => (F₀ w).D PUnit.unit) h_t :=
    { old := fleetPi_robust _ (fun w => detTapeFleet_pullable (u w) (F₀ w) hs₀)
      fresh := robustRelabelProj
                 (fleetPi_robust _ (fun w => detTapeFleet_pullable (Output.append (u w) a) (F₀ w) hs₀))
                 e_after.symm iso_after.symm
      v₁ := fleetPi_verified _ (fun w => detTapeFleet_pullable (u w) (F₀ w) hs₀)
              (fun w => (F₀ w).D PUnit.unit)
              (fun w => detTapeFleet_verified (u w) (F₀ w) hs₀)
      v₂ := verifiedRelabelProj
              (fleetPi_verified _ (fun w => detTapeFleet_pullable (Output.append (u w) a) (F₀ w) hs₀)
                (fun w => (F₀ w).D PUnit.unit)
                (fun w => detTapeFleet_verified (Output.append (u w) a) (F₀ w) hs₀))
              e_after.symm iso_after.symm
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
      pos := fun q => (F₀ q).pos PUnit.unit
      high := fun _ => hu }
  let tr_L := Alphabet.tracks s_sl S_sl f_sl hf_sl j_sl g_sl bands_sl top_sl
  let tr_R := Alphabet.tracks s_sl S_sl (Alphabet.enlarge s_sl f_sl)
    (Alphabet.typed s_sl S_sl f_sl hf_sl) (Alphabet.index s_sl C_sl j_sl)
    (Alphabet.action s_sl C_sl g_sl) (Alphabet.intervals s_sl C_sl bands_sl)
    (Alphabet.heights s_sl C_sl top_sl)
  have hl_low : ∀ z : U_sl, top_sl z ≤ t_top := fun z => (u z.1).low z.2
  have hv_tr : ∀ l ∈ T, ∀ k, weight l = 1 / (2 : ℝ) ^ k → ∀ _ : Q',
      levelTop H₀ k ≤ t_top :=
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
  have hsur_eq : Track.surcharge tr_L a.v a.κ = ∑ w : Q', surcharge (u w) a := by
    unfold Track.surcharge surcharge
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
theorem slice_play_net_le {K Q' ι₀ P Z R : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [Profiles] [Fintype Q'] [Nonempty Q'] [Fintype ι₀] [Fintype Z] [Fintype R]
    {S₀ : ι₀ → Sector} {t_top e H₀ h_t : ℝ} {b d : ℕ} [NeZero b]
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Q' → Tape K ι₀ S₀ t_top) (ds : List (Pass K ι₀ p₀ t_top))
    (F₀ : Q' → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (B : WindowPrice.System K) (r : R → Query K (Q' → Shadow.Vec K b) J)
    (ht₀ : 0 ≤ t_top) (hu : h_t ≤ levelTop H₀ d)
    (hv : ∀ l ∈ T, ∀ k, weight l = 1 / (2 : ℝ) ^ k → levelTop H₀ k ≤ t_top)
    (hm : ∀ j, legal ds (r j).m)
    (hr : ∀ j, (r j).t ≤ h_t) :
    (slicePage u F₀ hs₀).net B r ≤
      (slicePage (fun w => play (u w) ds) F₀ hs₀).net B r + ∑ w : Q', total (F₀ w) (u w) ds := by
  induction ds generalizing u with
  | nil =>
    simp [play, total]
  | cons a ds ih =>
    have hm1 : ∀ j, (r j).m = 0 ∨ ¬ a.v.resPrime.val ∣ (r j).m :=
      fun j => (legal_cons.mp (hm j)).1
    have hm2 : ∀ j, legal ds (r j).m :=
      fun j => (legal_cons.mp (hm j)).2
    have h1 := slice_append_net_le u a F₀ hs₀ B r ht₀ hu hv hm1 hr
    have h2 := ih (fun w => Output.append (u w) a) hm2
    have hsum : (∑ w : Q', bill (u w) a (F₀ w) + ∑ w : Q', total (F₀ w) (Output.append (u w) a) ds) =
        ∑ w : Q', total (F₀ w) (u w) (a :: ds) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [total]
    rw [← hsum]
    calc
      (slicePage u F₀ hs₀).net B r
          ≤ (slicePage (fun w => Output.append (u w) a) F₀ hs₀).net B r + ∑ w : Q', bill (u w) a (F₀ w) := h1
      _   ≤ ((slicePage (fun w => play (Output.append (u w) a) ds) F₀ hs₀).net B r +
              ∑ w : Q', total (F₀ w) (Output.append (u w) a) ds) + ∑ w : Q', bill (u w) a (F₀ w) :=
            add_le_add h2 le_rfl
      _   = (slicePage (fun w => play (u w) (a :: ds)) F₀ hs₀).net B r +
              (∑ w : Q', bill (u w) a (F₀ w) + ∑ w : Q', total (F₀ w) (Output.append (u w) a) ds) := by
            simp only [play, List.foldl_cons]; ring

theorem slice_play_budget_le {K Q' ι₀ P Z : Type} [Field K] [NumberField K]
    [Fintype Q'] [Fintype ι₀] [Fintype Z]
    {S₀ : ι₀ → Sector} {t_top e H₀ ω R_lim ρ : ℝ} {b d G : ℕ}
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Q' → Tape K ι₀ S₀ t_top) (ds : List (Pass K ι₀ p₀ t_top))
    (F₀ : Q' → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (ht₀ : 0 ≤ t_top) (hω : 0 < ω)
    (hw : ∀ w, Windows (u w) ds G)
    (hl : ∀ w, Limits (u w) ds (F₀ w) G ω R_lim)
    (hrho : Erdos137.Up.Calendar.eps G * R_lim ^ 8 ≤ ρ) :
    ∑ w : Q', total (F₀ w) (u w) ds ≤ ρ * (b * (Fintype.card Q' : ℝ) * ω) := by
  have hsingle : ∀ w : Q', total (F₀ w) (u w) ds ≤ ρ * (b * (1 : ℝ) * ω) := by
    intro w
    have htot := total_le (u w) ds (F₀ w) le_rfl
    rw [budget_eq_mixed] at htot
    have hm := mixed_cost (u w) ds (F₀ w) (hw w) (hl w) ht₀ hω hrho
    simpa [Fintype.card_unique] using htot.trans hm
  calc
    ∑ w : Q', total (F₀ w) (u w) ds
        ≤ ∑ _ : Q', ρ * (b * (1 : ℝ) * ω) := Finset.sum_le_sum fun w _ => hsingle w
    _   = ρ * (b * (Fintype.card Q' : ℝ) * ω) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

theorem pagePay_level_net {P_t : Type} [Fintype P_t] [DecidableEq P_t] {m : P_t → ℕ}
    (p : P_t) (t : Fin (m p))
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles]
    (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K)) (hp : M p = 1)
    {b : ℕ} {J : Sector} (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    {R : Type} [Fintype R]
    (r : Fin (m p) → R → Query K (OtherWords p t → Shadow.Vec K b) J)
    (U V : Fin (m p) → Page K (OtherWords p t) b J)
    (W : WindowPrice.System K) (d : Word m → ℝ) (ω credit ρ : ℝ)
    (hs : 0 < pageScale p t b ω)
    (hr : ∀ i, (U i).net W (withPrefix p t M c hc r d i) ≤
      (V i).net W (withPrefix p t M c hc r d i) + ρ * pageScale p t b ω) :
    pagePay p t M c hc r U W ω credit d - ρ ≤ pagePay p t M c hc r V W ω credit d := by
  have : Nonempty (Fin (m p)) := ⟨t⟩
  rw [pagePay_eq p t M c hc r U W hp, pagePay_eq p t M c hc r V W hp,
      ← Finset.expect_const (Finset.univ_nonempty (α := Fin (m p))) ρ, ← Finset.expect_sub_distrib]
  refine Finset.expect_le_expect fun i _ => ?_
  have h := div_le_div_of_nonneg_right (hr i) hs.le
  rw [add_div, mul_div_cancel_right₀ _ hs.ne'] at h
  linarith only [h]

section CoordPiPlan

attribute [local instance] Erdos137.Calibration.pageFintype

variable {K Λ σ ι₀ P Z : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles]
  {G n b : ℕ} [hn : NeZero n] [NeZero b] [Fintype Λ] [Nonempty Λ]
  [Fintype ι₀] [Fintype Z]
  {S₀ : ι₀ → Sector} {t_top e H₀ : ℝ} {p₀ : PUnit.{1} → P → Fin b → ι₀}
  {weight : P → ℝ} {I : P → Fin b → Sector}
  {d : ℕ} {T : Finset P} {J : Sector}

omit [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b] [Fintype ι₀] in
def coordSeq (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (a : History G σ) (q : Fin G → Fin n) : List (Pass K ι₀ p₀ t_top) :=
  Joint.run (fun i s ys => ys ++ passes i s (q i)) [] a G

omit [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b] [Fintype ι₀] in
theorem coordSeq_empty (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (q : Fin G → Fin n) :
    coordSeq passes (fun _ => none) q = [] :=
  Joint.run_empty _ _ _

omit [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b] [Fintype ι₀] in
theorem coordSeq_update (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    {a : History G σ} {r : Fin G} (hf : Filled r.val a) (z : σ) (q : Fin G → Fin n) :
    coordSeq passes (Function.update a r (some z)) q =
      coordSeq passes a q ++ passes r z (q r) :=
  Joint.run_step (fun i s ys => ys ++ passes i s (q i)) [] a r z hf

omit [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b] in
def coordTape (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (a : History G σ) (q : Fin G → Fin n) : Tape K ι₀ S₀ t_top :=
  play (init₀ q) (coordSeq passes a q)

omit [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b] in
theorem coordTape_empty (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top)) (q : Fin G → Fin n) :
    coordTape init₀ passes (fun _ => none) q = init₀ q := by
  simp [coordTape, coordSeq_empty, play]

omit [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b] in
theorem coordTape_update (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    {a : History G σ} {r : Fin G} (hf : Filled r.val a) (z : σ) (q : Fin G → Fin n) :
    coordTape init₀ passes (Function.update a r (some z)) q =
      play (coordTape init₀ passes a q) (passes r z (q r)) := by
  simp [coordTape, coordSeq_update passes hf z q, play, List.foldl_append]

@[reducible] def globalFleet (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (a : History G σ) :=
  fleetPi (A_q := fun q => (coordTape init₀ passes a q).A)
    (x_q := fun q l x i => (coordTape init₀ passes a q).f (p₀ PUnit.unit l i) x)
    (H_q := fun _ => H₀)
    (fun q : Fin G → Fin n => detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀)
    (fun q => detTapeFleet_pullable (coordTape init₀ passes a q) (F₀ q) hs₀)

@[reducible] def globalPage (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (a : History G σ) : Page K (Fin G → Fin n) b J :=
  page (globalFleet init₀ passes F₀ hs₀ a)
    (testPi fun q => (coordTape init₀ passes a q).marks)
    (∑ q, Alphabet.capacity S₀ (coordTape init₀ passes a q).key
      (coordTape init₀ passes a q).bands (coordTape init₀ passes a q).top)

@[reducible] def globalPackets (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω : ℝ) (base0 : ℝ) (a : History G σ) : Packets K Λ G n b :=
  packet c hc (globalPage init₀ passes F₀ hs₀ a) k top ω
    (fun l => base0 + top * Packets.prefixRate K (k l))

def sliceWord {G n : ℕ} (p : Fin G) (_t₀ i : Fin n)
    (w : OtherWords (m := fun _ : Fin G => n) p _t₀) : Fin G → Fin n :=
  Function.update w.1 p i

omit [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b] in
@[simp] lemma sliceWord_self {G n : ℕ} (p : Fin G) (t₀ i : Fin n)
    (w : OtherWords (m := fun _ : Fin G => n) p t₀) :
    sliceWord p t₀ i w p = i :=
  Function.update_self ..

def sliceWordEquiv {G n : ℕ} (p : Fin G) (t₀ : Fin n) :
    (Fin G → Fin n) ≃ Σ i : Fin n, OtherWords (m := fun _ : Fin G => n) p t₀ where
  toFun q := ⟨q p, ⟨Function.update q p t₀, Function.update_self ..⟩⟩
  invFun x := sliceWord p t₀ x.1 x.2
  left_inv q := by
    ext r
    rcases eq_or_ne r p with rfl | hr
    · simp [sliceWord]
    · simp [sliceWord, hr]
  right_inv x := by
    rcases x with ⟨i, ⟨w, hw⟩⟩
    refine Sigma.ext (by simp [sliceWord_self]) (heq_of_eq (Subtype.ext ?_))
    ext r
    rcases eq_or_ne r p with rfl | hr
    · simp [hw]
    · simp [sliceWord, hr]

private def sliceModQuery {G n b : ℕ} (p : Fin G) (t₀ : Fin n)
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

set_option maxHeartbeats 2400000 in
theorem globalPackets_slice_step_le
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (W : WindowPrice.System K)
    (ht₀ : 0 ≤ t_top) (hω : 0 < ω)
    (h_t : ℝ) (hht : top ≤ h_t)
    (hu : h_t ≤ levelTop H₀ d)
    (hv : ∀ l ∈ T, ∀ k', weight l = 1 / (2 : ℝ) ^ k' → levelTop H₀ k' ≤ t_top)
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
    fun l' i q' => sliceModQuery p t₀ c hc (k l') top i q'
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
              ∑ q : Fin G → Fin n, (coordTape init₀ passes hist q).marks.pull
                ((localPi _ q).comp (globalFleet init₀ passes F₀ hs₀ hist).work.loc) := by
            rw [testPi, map_sum]
            refine Finset.sum_congr rfl fun q _ => test_pull_pull _ _ _
          have h1_r :
              (∑ i : Fin n, (((testPi fun w => (u_sl hist i w).marks).pull
                (sliceFleet (u_sl hist i) (F_sl i) hs₀).work.loc).pull
                (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc) =
              ∑ x : (Σ i : Fin n, OtherWords (m := fun _ : Fin G => n) p t₀),
                (u_sl hist x.1 x.2).marks.pull
                  (((localPi _ x.2).comp (sliceFleet (u_sl hist x.1) (F_sl x.1) hs₀).work.loc).comp
                    ((localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) x.1).comp iso_loc)) := by
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [test_pull_pull (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i) iso_loc,
                test_pull_pull (sliceFleet (u_sl hist i) (F_sl i) hs₀).work.loc _,
                testPi, map_sum]
            exact Finset.sum_congr rfl fun w _ => test_pull_pull _ _ _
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
                  ((localPi _ q').comp (globalFleet init₀ passes F₀ hs₀ hist).work.loc) =
                ((u_sl hist i w).marks).pull
                  (((localPi _ w).comp (sliceFleet (u_sl hist i) (F_sl i) hs₀).work.loc).comp
                    ((localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i).comp iso_loc)) := by
            intro i w q' hq'
            subst hq'
            exact test_pull_congr _ _ rfl _
          exact hpt (q p) ⟨Function.update q p t₀, Function.update_self ..⟩ q heq_q.symm
        have h2 : testPi (fun q => (detTapeFleet (coordTape init₀ passes hist q) (F₀ q) hs₀).work.aux) =
            ∑ i : Fin n, (((sliceFleet (u_sl hist i) (F_sl i) hs₀).work.aux).pull
              (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc := by
          have h2_r :
              (∑ i : Fin n, (((sliceFleet (u_sl hist i) (F_sl i) hs₀).work.aux).pull
                (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i)).pull iso_loc) =
              ∑ x : (Σ i : Fin n, OtherWords (m := fun _ : Fin G => n) p t₀),
                (detTapeFleet (u_sl hist x.1 x.2) (F_sl x.1 x.2) hs₀).work.aux.pull
                  ((localPi _ x.2).comp
                    ((localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) x.1).comp iso_loc)) := by
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [test_pull_pull (localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i) iso_loc]
            change (testPi fun w => (detTapeFleet (u_sl hist i w) (F_sl i w) hs₀).work.aux).pull
              ((localPi (fun j => (sliceFleet (u_sl hist j) (F_sl j) hs₀).work.env) i).comp iso_loc) = _
            rw [testPi, map_sum]
            exact Finset.sum_congr rfl fun w _ => test_pull_pull _ _ _
          rw [testPi, h2_r]
          refine Fintype.sum_equiv (sliceWordEquiv p t₀) _ _ fun q => ?_
          have heq_q : sliceWord p t₀ (q p) ⟨Function.update q p t₀, Function.update_self ..⟩ = q := by
            ext r
            rcases eq_or_ne r p with rfl | hr
            · simp [sliceWord]
            · simp [sliceWord, hr]
          have hpt : ∀ (i : Fin n) (w : OtherWords (m := fun _ : Fin G => n) p t₀)
              (q' : Fin G → Fin n), q' = sliceWord p t₀ i w →
              ((detTapeFleet (coordTape init₀ passes hist q') (F₀ q') hs₀).work.aux).pull (localPi _ q') =
                ((detTapeFleet (u_sl hist i w) (F_sl i w) hs₀).work.aux).pull
                  ((localPi _ w).comp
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
                Test.run (.tap ⟨c u_b, fun x => (globalPage init₀ passes F₀ hs₀ hist).value x q u_b,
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
    · exact (slice_play_net_le (u_sl a i) (passes p s i) (F_sl i) hs₀ W _ ht₀ hu hv hm_wp hr_wp).trans
        (add_le_add le_rfl h_cost)

theorem globalPackets_comparison
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (W : WindowPrice.System K)
    {B H D ρ : ℝ}
    (ht₀ : 0 ≤ t_top) (htop : D + (G : ℝ) * H ≤ top) (hω : 0 < ω)
    (hu : top ≤ levelTop H₀ d)
    (hv : ∀ l ∈ T, ∀ k', weight l = 1 / (2 : ℝ) ^ k' → levelTop H₀ k' ≤ t_top)
    (hcop : ∀ p s i l', passes p s i = [] ∨ legal (passes p s i) (k l'))
    (hρ : 0 ≤ ρ)
    (hstep : ∀ p a, Filled p.val a → ∀ s i, passes p s i = [] ∨
      ∑ w : OtherWords (m := fun _ : Fin G => n) p ⟨0, NeZero.pos n⟩,
        total (F₀ (sliceWord p ⟨0, NeZero.pos n⟩ i w))
          (coordTape init₀ passes a (sliceWord p ⟨0, NeZero.pos n⟩ i w)) (passes p s i) ≤
      ρ * pageScale (m := fun _ : Fin G => n) p ⟨0, NeZero.pos n⟩ b ω) :
    Comparison (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0) W B H D ρ := by
  intro p x hx s l
  exact globalPackets_slice_step_le init₀ passes F₀ hs₀ c hc k top ω base0 W
    ht₀ hω top le_rfl hu hv hx.used s l x.mat (hx.fresh p le_rfl).1
    (Calibration.depth D x.step) (fun q => (hx.depth_le D q).trans htop)
    (hcop p s) hρ (hstep p x.history hx.used s)

theorem globalPackets_error_step
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (W : WindowPrice.System K)
    {ρ : ℝ}
    (ht₀ : 0 ≤ t_top) (hω : 0 < ω)
    (hu : top ≤ levelTop H₀ d)
    (hv : ∀ l ∈ T, ∀ k', weight l = 1 / (2 : ℝ) ^ k' → levelTop H₀ k' ≤ t_top)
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
  exact sub_le_sub (globalPackets_slice_step_le init₀ passes F₀ hs₀ c hc k top ω base0 W
    ht₀ hω top le_rfl hu hv ha s l (fun _ => 1) rfl (fun _ => t) (fun _ => ht)
    (hcop p s) hρ (hstep p a ha s)) le_rfl

private def coordModQuery {b : ℕ} (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : ℕ) (top : ℝ) (u : Fin b) :
    Query K (PUnit.{1} → Shadow.Vec K b) J where
  g := {
    toFun := fun v => v PUnit.unit u
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  cut := c u
  narrow := (hc u).trans (c u).le
  t := top
  m := k

set_option maxHeartbeats 1800000 in
include hn in
theorem globalPackets_endpoints
    {α β : Type} (C : Menu K α β σ G n)
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 ε : ℝ) (W : WindowPrice.System K) (a : History G σ)
    (hJ : J.mass = ω) (hω : 0 < ω) (htop : 0 ≤ top) (hk : ∀ l, 0 < k l)
    (hm_top : ∀ q i, top ≤ (coordTape init₀ passes a q).top i)
    (hu : top ≤ levelTop H₀ d)
    {ρ : ℝ} (E_q : (Fin G → Fin n) → ℝ)
    (hE : ∀ q, ∀ M : ScaledModel W.v₀ 0,
      ((coordTape init₀ passes a q).leaves M top).UB ⊥
        (Asymptotic.const M.U (top * (E_q q + (coordTape init₀ passes a q).length))))
    (herr : (∑ q : Fin G → Fin n, (coordTape init₀ passes a q).allowance (F₀ q) p₀) ≤
      ρ * Joint.scale G n b ω)
    (hl_base : ρ ≤ base0 + ε)
    (hw_top : top * (∑ q : Fin G → Fin n, E_q q) ≤
      (top * C.slope 1 + (base0 + ε - ρ)) * Joint.scale G n b ω) :
    ∀ l,
      Packets.error W (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a) l (C.slope (k l)) 0 ≤ ε ∧
      Packets.error W (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a) l (C.slope (k l)) top ≤ ε := by
  let P_a := globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a
  let U_a := globalPage init₀ passes F₀ hs₀ a
  have hsc : 0 < Joint.scale G n b ω := by
    unfold Joint.scale
    have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
    have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
    have hc' : (0 : ℝ) < Fintype.card (Fin G → Fin n) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hbase_eq : ∀ l, P_a.base l =
      base0 + U_a.base / Joint.scale G n b ω + top * Packets.prefixRate K (k l) := by
    intro l
    change U_a.base / Joint.scale G n b ω + (base0 + top * Packets.prefixRate K (k l)) = _
    ring
  have hlow : ∀ l, W.C.cost (P_a.T l) / Joint.scale G n b ω ≤
      base0 + U_a.base / Joint.scale G n b ω + top * Packets.prefixRate K (k l) + ε := by
    intro l
    have hcost_low : W.C.cost (P_a.T l) ≤ U_a.base +
        (∑ q, (coordTape init₀ passes a q).allowance (F₀ q) p₀) +
        Joint.scale G n b ω * (top * Packets.prefixRate K (k l)) := by
      refine cold_ub W fun M => ?_
      have hp := prefix_cost U_a M c hc (hk l) htop
      rw [hJ] at hp
      have hm_ub : (U_a.marker.read M).UB ⊥
          (Asymptotic.const M.U (U_a.base + ∑ q, (coordTape init₀ passes a q).allowance (F₀ q) p₀)) := by
        dsimp only [U_a, globalPage, page]
        have hmark_eq : ((testPi fun q => (coordTape init₀ passes a q).marks).pull
              (globalFleet init₀ passes F₀ hs₀ a).work.loc +
              (globalFleet init₀ passes F₀ hs₀ a).work.aux) =
            testPi fun q =>
              (coordTape init₀ passes a q).marks.pull (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.loc +
                (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.aux := by
          change ((testPi fun q => (coordTape init₀ passes a q).marks).pull
                (globalFleet init₀ passes F₀ hs₀ a).work.loc +
              testPi (fun q => (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.aux)) = _
          simp only [testPi, map_sum, map_add, Finset.sum_add_distrib]
          refine congrArg (· + _) (Finset.sum_congr rfl fun q _ => ?_)
          exact (test_pull_pull (localPi (fun q' => (coordTape init₀ passes a q').A) q)
              (globalFleet init₀ passes F₀ hs₀ a).work.loc _).trans
            ((test_pull_congr _ _ rfl _).trans
              (test_pull_pull (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.loc
                (localPi (fun q' => (detTapeFleet (coordTape init₀ passes a q') (F₀ q') hs₀).work.env) q) _).symm)
        have hbase_sum : (∑ q : Fin G → Fin n, (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.base) +
              (∑ q : Fin G → Fin n, Alphabet.capacity S₀ (coordTape init₀ passes a q).key
                (coordTape init₀ passes a q).bands (coordTape init₀ passes a q).top) +
              ∑ q, (coordTape init₀ passes a q).allowance (F₀ q) p₀ =
            ∑ q : Fin G → Fin n,
              ((detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.base +
                Alphabet.capacity S₀ (coordTape init₀ passes a q).key
                  (coordTape init₀ passes a q).bands (coordTape init₀ passes a q).top +
                (coordTape init₀ passes a q).allowance (F₀ q) p₀) := by
          simp only [← Finset.sum_add_distrib]
        rw [hmark_eq, hbase_sum]
        exact read_testPi_ub M _ _ fun q => det_low_bound (coordTape init₀ passes a q) (F₀ q) hs₀ M
          (fun i => htop.trans (hm_top q i))
      have hT_read : ((P_a.T l).read M) = (U_a.marker.read M ⊔ (outputs (modrow c hc (k l) top) U_a.typed).read M) := by
        change ((U_a.marker + outputs (modrow c hc (k l) top) U_a.typed).read M) = _
        rw [Test.read_add]
      rw [hT_read, add_assoc]
      have hsup := hm_ub.sup hp
      rw [sup_idem, ← (Asymptotic.const M.U).map_add] at hsup
      exact hsup.weaken (Asymptotic.const_le.mpr (by linarith only))
    rw [div_le_iff₀ hsc, add_mul, add_mul, add_mul, div_mul_cancel₀ _ hsc.ne']
    linarith only [hcost_low, herr, mul_le_mul_of_nonneg_right hl_base hsc.le]
  have hhigh : W.C.cost (U_a.marker + P_a.modular top 0) / Joint.scale G n b ω ≤
      base0 + U_a.base / Joint.scale G n b ω + top * C.slope 1 + ε := by
    have hcost_hi : W.C.cost (U_a.marker + P_a.modular top 0) ≤
        U_a.base + (∑ q, (coordTape init₀ passes a q).allowance (F₀ q) p₀) +
          top * (∑ q : Fin G → Fin n, E_q q) := by
      rw [zero_output (top := top) U_a c hc k ω (fun l => base0 + top * Packets.prefixRate K (k l))]
      refine cold_ub W fun M => ?_
      dsimp only [U_a, globalPage, page]
      have heq_test :
          ((testPi fun q => (coordTape init₀ passes a q).marks).pull
              (globalFleet init₀ passes F₀ hs₀ a).work.loc +
              (globalFleet init₀ passes F₀ hs₀ a).work.aux) +
            outputs (modrow c hc 0 top) (vector_typed (globalFleet init₀ passes F₀ hs₀ a)) =
          testPi fun q =>
            ((coordTape init₀ passes a q).marks.pull (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.loc +
              (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.aux) +
              outputs (coordModQuery c hc 0 top) (vector_typed (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀)) := by
        change ((testPi fun q => (coordTape init₀ passes a q).marks).pull
              (globalFleet init₀ passes F₀ hs₀ a).work.loc +
            testPi (fun q => (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.aux)) +
          outputs (modrow c hc 0 top) (vector_typed (globalFleet init₀ passes F₀ hs₀ a)) = _
        simp only [testPi]
        have hm1 : ((∑ q, (coordTape init₀ passes a q).marks.pull (localPi _ q)).pull
              (globalFleet init₀ passes F₀ hs₀ a).work.loc) =
            ∑ q, ((coordTape init₀ passes a q).marks.pull
              (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.loc).pull
              (localPi (fun q' => (detTapeFleet (coordTape init₀ passes a q') (F₀ q') hs₀).work.env) q) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          exact (test_pull_pull (localPi (fun q' => (coordTape init₀ passes a q').A) q)
              (globalFleet init₀ passes F₀ hs₀ a).work.loc _).trans
            ((test_pull_congr _ _ rfl _).trans
              (test_pull_pull (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.loc
                (localPi (fun q' => (detTapeFleet (coordTape init₀ passes a q') (F₀ q') hs₀).work.env) q) _).symm)
        have hm2 : outputs (modrow c hc 0 top) (vector_typed (globalFleet init₀ passes F₀ hs₀ a)) =
            ∑ q, (outputs (coordModQuery c hc 0 top)
              (vector_typed (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀))).pull
              (localPi (fun q' => (detTapeFleet (coordTape init₀ passes a q') (F₀ q') hs₀).work.env) q) := by
          simp only [outputs, Fintype.sum_prod_type, map_sum, Test.pull_run, Cmd.pull, Tap.pull]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ => ?_
          exact congrArg (fun z => Test.run (.tap z) top) (Tap.ext rfl rfl rfl)
        rw [hm1, hm2]
        simp only [← Finset.sum_add_distrib, ← map_add, add_assoc]
      have hub := read_testPi_ub M _ _ fun q =>
        det_high_bound (coordTape init₀ passes a q) (F₀ q) hs₀ M htop (hm_top q) (hE q M) hu
          (coordModQuery c hc 0 top) (fun _ => le_rfl)
      rw [← heq_test] at hub
      refine hub.weaken (Asymptotic.const_le.mpr (le_of_eq ?_))
      have hcard_e : (∑ q : Fin G → Fin n,
          ((detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.base +
            Alphabet.capacity S₀ (coordTape init₀ passes a q).key
              (coordTape init₀ passes a q).bands (coordTape init₀ passes a q).top +
            (coordTape init₀ passes a q).allowance (F₀ q) p₀ +
            top * (E_q q + (coordTape init₀ passes a q).length - (coordTape init₀ passes a q).length))) =
          (∑ q : Fin G → Fin n, (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.base) +
            (∑ q : Fin G → Fin n, Alphabet.capacity S₀ (coordTape init₀ passes a q).key
              (coordTape init₀ passes a q).bands (coordTape init₀ passes a q).top) +
            (∑ q, (coordTape init₀ passes a q).allowance (F₀ q) p₀) +
            top * (∑ q : Fin G → Fin n, E_q q) := by
        simp_rw [add_sub_cancel_right]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact hcard_e
    rw [div_le_iff₀ hsc, add_mul, add_mul, add_mul, div_mul_cancel₀ _ hsc.ne']
    linarith only [hcost_hi, herr, hw_top]
  intro l
  exact Packets.endpoints W P_a l top C k U_a.marker _ ε
    (shape c hc U_a k top ω _) hbase_eq (fun m => by rw [hbase_eq]; exact hlow m) hhigh

theorem globalPackets_select
    {α β : Type} [Fintype σ] [Nonempty σ] (C : Menu K α β σ G n)
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (W : WindowPrice.System K)
    {B H D cap η ε ζ ρ : ℝ} {g : ℕ}
    (s : SweepScale C k B top cap)
    (data : ∀ i ≤ G, ∀ a : History G σ, (∀ q, a q = none ↔ i ≤ q.val) →
      RawPacket C k (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0) s a)
    (ht₀ : 0 ≤ t_top) (hω : 0 < ω) (hρ : 0 ≤ ρ) (hζ : 0 ≤ ζ)
    (hu : top ≤ levelTop H₀ d)
    (hv : ∀ l ∈ T, ∀ k', weight l = 1 / (2 : ℝ) ^ k' → levelTop H₀ k' ≤ t_top)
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
    (hgap : 2 * remainder H ((g : ℝ) ^ 2) cap (overhead K) 0 (ε + 2 * (ζ + G * ρ)) < (G : ℝ) * η) :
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
      have hstep' := globalPackets_error_step init₀ passes F₀ hs₀ c hc k top ω base0 W
        ht₀ hω hu hv hcop hρ hstep p a' hf s' l (C.slope (k l)) hmid_top
      rw [he] at hstep'
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact (sub_le_sub (ih (by omega) a' hf) le_rfl).trans hstep'
  have hr_ov : 0 ≤ overhead K :=
    Finset.sum_nonneg fun _ _ => add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hy : 1 ≤ (g : ℝ) ^ 2 := one_le_pow₀ hg
  have hcmp : Comparison P_fn W B H D ρ :=
    globalPackets_comparison init₀ passes F₀ hs₀ c hc k top ω base0 W ht₀ hdtop hω hu hv hcop hρ hstep
  have hpd : ∀ i ≤ G, ∀ a : History G σ, Filled i a → PacketData C k P_fn W s a (ε + 2 * (ζ + G * ρ)) := by
    intro i hi a ha
    let u := data i hi a ha
    refine ⟨u, fun l x hx => ?_⟩
    have hh := hprop l i hi a ha
    refine reflected_bound htop (by positivity)
      (Packets.error_convex W (P_fn a) l (C.slope (k l)) top u.pos)
      (ends i hi a ha l).1 (ends i hi a ha l).2 ?_ hx
    linarith only [hh, initial l, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ G) hρ]
  obtain ⟨p, x, hx, _, he⟩ := selected P_fn W C k s.hB hH hg hG hcap hcap' hr_ov
    (fun i hi x hx l => sweep_bounds C k P_fn W s hx (hpd i hi x.history hx.used) l hH hy hD ht)
    hcmp hgap
  exact ⟨p, x, hx, by simpa using he⟩

end CoordPiPlan

end UniformPiPlanSection

end

end Erdos137.FinalPlan

#print axioms Erdos137.FinalPlan.detTapeFleet_out_within
#print axioms Erdos137.FinalPlan.within_norm_le
#print axioms Erdos137.FinalPlan.slice_append_net_le
#print axioms Erdos137.FinalPlan.slice_play_net_le
#print axioms Erdos137.FinalPlan.slice_play_budget_le
#print axioms Erdos137.FinalPlan.globalPackets_comparison
#print axioms Erdos137.FinalPlan.globalPackets_error_step
#print axioms Erdos137.FinalPlan.globalPackets_endpoints
#print axioms Erdos137.FinalPlan.globalPackets_select
