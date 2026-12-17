import UpFinalPlanBounds
import UpFinalPlanBox
import UpFinalStageTime
import UpFinalStageNoBasal
import UpFinalSheetHelpers
import UpJetMarkPlaced
import ScalarFramePriorMarkerCost

set_option autoImplicit false

namespace Erdos137.FinalSheetAssembly

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlan
open Erdos137.FinalStage Erdos137.FinalClose Erdos137.FinalSheetHelpers
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative

open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- New mark tags introduced by a single `Pass`. -/
abbrev PassNewTag {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} (a : Pass K ι p t) : Type :=
  Σ j : ι, Σ i : a.ix j, Fin (a.tiles.n j i)

def passNewKey {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} (a : Pass K ι p t) (b : PassNewTag a) : ι :=
  b.1

def passNewAct {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} (a : Pass K ι p t) (b : PassNewTag a) : Gal(K/ℚ) :=
  (a.s b.1).g b.2.1

def passNewBand {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} (a : Pass K ι p t) (b : PassNewTag a) : Band :=
  a.tiles.B b.1 b.2.1 b.2.2

def passNewTagCast {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} {a₁ a₂ : Pass K ι p t} (h : a₁ = a₂) :
    PassNewTag a₁ ≃ PassNewTag a₂ := by
  subst h; exact Equiv.refl _

@[simp] theorem passNewTagCast_key {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} {a₁ a₂ : Pass K ι p t} (h : a₁ = a₂)
    (b : PassNewTag a₁) :
    passNewKey a₂ (passNewTagCast h b) = passNewKey a₁ b := by
  subst h; rfl

@[simp] theorem passNewTagCast_act {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} {a₁ a₂ : Pass K ι p t} (h : a₁ = a₂)
    (b : PassNewTag a₁) :
    passNewAct a₂ (passNewTagCast h b) = passNewAct a₁ b := by
  subst h; rfl

@[simp] theorem passNewTagCast_band {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} {a₁ a₂ : Pass K ι p t} (h : a₁ = a₂)
    (b : PassNewTag a₁) :
    passNewBand a₂ (passNewTagCast h b) = passNewBand a₁ b := by
  subst h; rfl

/-- Recursive tag sum for a list of passes, avoiding `Fin ds.length` casts. -/
def ListPassTag {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} : List (Pass K ι p t) → Type
  | [] => PEmpty
  | a :: ds => PassNewTag a ⊕ ListPassTag ds

instance instFintypeListPassTag {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} :
    ∀ ds : List (Pass K ι p t), Fintype (ListPassTag ds)
  | [] => inferInstanceAs (Fintype PEmpty)
  | a :: ds =>
      letI : Fintype (ListPassTag ds) := instFintypeListPassTag ds
      inferInstanceAs (Fintype (PassNewTag a ⊕ ListPassTag ds))

def listPassKey {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} :
    ∀ (ds : List (Pass K ι p t)), ListPassTag ds → ι
  | [] => PEmpty.elim
  | a :: ds => Sum.elim (passNewKey a) (listPassKey ds)

def listPassAct {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} :
    ∀ (ds : List (Pass K ι p t)), ListPassTag ds → Gal(K/ℚ)
  | [] => PEmpty.elim
  | a :: ds => Sum.elim (passNewAct a) (listPassAct ds)

def listPassBand {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} :
    ∀ (ds : List (Pass K ι p t)), ListPassTag ds → Band
  | [] => PEmpty.elim
  | a :: ds => Sum.elim (passNewBand a) (listPassBand ds)

/-- Exact equivalence `u.U ⊕ ListPassTag ds ≃ (Output.play u ds).U` preserving `key/act/bands/top`. -/
def playTagsEquiv {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) : ∀ (ds : List (Pass K ι p t)),
      u.U ⊕ ListPassTag ds ≃ (Output.play u ds).U
  | [] => Equiv.sumEmpty u.U PEmpty
  | a :: ds =>
      ((Equiv.sumAssoc u.U (PassNewTag a) (ListPassTag ds)).symm).trans
        (playTagsEquiv (Output.append u a) ds)

theorem playTagsEquiv_key {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) (ds : List (Pass K ι p t)) (z : u.U ⊕ ListPassTag ds) :
    (Output.play u ds).key (playTagsEquiv u ds z) = Sum.elim u.key (listPassKey ds) z := by
  induction ds generalizing u with
  | nil => cases z with | inl x => rfl | inr x => exact x.elim
  | cons a ds ih =>
    refine (ih (Output.append u a) ((Equiv.sumAssoc u.U (PassNewTag a) (ListPassTag ds)).symm z)).trans ?_
    rcases z with x | (y | w) <;> rfl

theorem playTagsEquiv_act {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) (ds : List (Pass K ι p t)) (z : u.U ⊕ ListPassTag ds) :
    (Output.play u ds).act (playTagsEquiv u ds z) = Sum.elim u.act (listPassAct ds) z := by
  induction ds generalizing u with
  | nil => cases z with | inl x => rfl | inr x => exact x.elim
  | cons a ds ih =>
    refine (ih (Output.append u a) ((Equiv.sumAssoc u.U (PassNewTag a) (ListPassTag ds)).symm z)).trans ?_
    rcases z with x | (y | w) <;> rfl

theorem playTagsEquiv_bands {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) (ds : List (Pass K ι p t)) (z : u.U ⊕ ListPassTag ds) :
    (Output.play u ds).bands (playTagsEquiv u ds z) = Sum.elim u.bands (listPassBand ds) z := by
  induction ds generalizing u with
  | nil => cases z with | inl x => rfl | inr x => exact x.elim
  | cons a ds ih =>
    refine (ih (Output.append u a) ((Equiv.sumAssoc u.U (PassNewTag a) (ListPassTag ds)).symm z)).trans ?_
    rcases z with x | (y | w) <;> rfl

theorem playTagsEquiv_top {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) (ds : List (Pass K ι p t)) (z : u.U ⊕ ListPassTag ds) :
    (Output.play u ds).top (playTagsEquiv u ds z) = Sum.elim u.top (fun _ => t) z := by
  induction ds generalizing u with
  | nil => cases z with | inl x => rfl | inr x => exact x.elim
  | cons a ds ih =>
    refine (ih (Output.append u a) ((Equiv.sumAssoc u.U (PassNewTag a) (ListPassTag ds)).symm z)).trans ?_
    rcases z with x | (y | w) <;> rfl

/-- When `u.U` is empty (`multiLeafInitTape`), `ListPassTag ds ≃ (Output.play u ds).U`. -/
def emptyPlayTagsEquiv {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) [IsEmpty u.U] (ds : List (Pass K ι p t)) :
    ListPassTag ds ≃ (Output.play u ds).U :=
  (Equiv.emptySum u.U (ListPassTag ds)).symm.trans (playTagsEquiv u ds)

theorem emptyPlayTagsEquiv_specs {K ι P Q : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (u : Tape K ι S t) [IsEmpty u.U] (ds : List (Pass K ι p t)) (z : ListPassTag ds) :
    (Output.play u ds).key (emptyPlayTagsEquiv u ds z) = listPassKey ds z ∧
    (Output.play u ds).act (emptyPlayTagsEquiv u ds z) = listPassAct ds z ∧
    (Output.play u ds).bands (emptyPlayTagsEquiv u ds z) = listPassBand ds z ∧
    (Output.play u ds).top (emptyPlayTagsEquiv u ds z) = t :=
  ⟨playTagsEquiv_key u ds (.inr z), playTagsEquiv_act u ds (.inr z),
   playTagsEquiv_bands u ds (.inr z), playTagsEquiv_top u ds (.inr z)⟩

def listPassTagAppend {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} :
    ∀ (l₁ l₂ : List (Pass K ι p t)), ListPassTag l₁ ⊕ ListPassTag l₂ ≃ ListPassTag (l₁ ++ l₂)
  | [], l₂ => Equiv.emptySum PEmpty (ListPassTag l₂)
  | a :: l₁, l₂ =>
      (Equiv.sumAssoc (PassNewTag a) (ListPassTag l₁) (ListPassTag l₂)).trans
        ((Equiv.refl (PassNewTag a)).sumCongr (listPassTagAppend l₁ l₂))

theorem listPassTagAppend_specs {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (l₁ l₂ : List (Pass K ι p t)) (z : ListPassTag l₁ ⊕ ListPassTag l₂) :
    listPassKey (l₁ ++ l₂) (listPassTagAppend l₁ l₂ z) =
      Sum.elim (listPassKey l₁) (listPassKey l₂) z ∧
    listPassAct (l₁ ++ l₂) (listPassTagAppend l₁ l₂ z) =
      Sum.elim (listPassAct l₁) (listPassAct l₂) z ∧
    listPassBand (l₁ ++ l₂) (listPassTagAppend l₁ l₂ z) =
      Sum.elim (listPassBand l₁) (listPassBand l₂) z := by
  induction l₁ with
  | nil =>
    cases z with
    | inl x => exact x.elim
    | inr x => exact ⟨rfl, rfl, rfl⟩
  | cons a l₁ ih =>
    rcases z with (x | x) | y
    · exact ⟨rfl, rfl, rfl⟩
    · exact ih (.inl x)
    · exact ih (.inr y)

def listPassTagCast {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} {l₁ l₂ : List (Pass K ι p t)} (h : l₁ = l₂) :
    ListPassTag l₁ ≃ ListPassTag l₂ := by
  subst h; exact Equiv.refl _

theorem listPassTagCast_specs {K ι P Q : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} {l₁ l₂ : List (Pass K ι p t)} (h : l₁ = l₂)
    (z : ListPassTag l₁) :
    listPassKey l₂ (listPassTagCast h z) = listPassKey l₁ z ∧
    listPassAct l₂ (listPassTagCast h z) = listPassAct l₁ z ∧
    listPassBand l₂ (listPassTagCast h z) = listPassBand l₁ z := by
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- Recursive dependent sum along a list `L : List α`. -/
def ListBindTag {α : Type} (g : α → Type) : List α → Type
  | [] => PEmpty
  | a :: L => g a ⊕ ListBindTag g L

def listPassTagMapFlatten {K ι P Q α : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} (f : α → List (Pass K ι p t)) :
    ∀ (L : List α), ListBindTag (fun a => ListPassTag (f a)) L ≃ ListPassTag ((L.map f).flatten)
  | [] => Equiv.refl PEmpty
  | a :: L =>
      ((Equiv.refl (ListPassTag (f a))).sumCongr (listPassTagMapFlatten f L)).trans
        (listPassTagAppend (f a) ((L.map f).flatten))

theorem listPassTagMapFlatten_specs {K ι P Q α : Type} [Field K] [NumberField K]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι} (f : α → List (Pass K ι p t)) :
    ∀ (L : List α) (z : ListBindTag (fun a => ListPassTag (f a)) L),
      (listPassKey ((L.map f).flatten) (listPassTagMapFlatten f L z),
       listPassAct ((L.map f).flatten) (listPassTagMapFlatten f L z),
       listPassBand ((L.map f).flatten) (listPassTagMapFlatten f L z)) =
      match L, z with
      | [], x => x.elim
      | a :: _, .inl x => (listPassKey (f a) x, listPassAct (f a) x, listPassBand (f a) x)
      | _ :: L', .inr y =>
          (listPassKey ((L'.map f).flatten) (listPassTagMapFlatten f L' y),
           listPassAct ((L'.map f).flatten) (listPassTagMapFlatten f L' y),
           listPassBand ((L'.map f).flatten) (listPassTagMapFlatten f L' y))
  | [], z => z.elim
  | a :: L, .inl x => by
      obtain ⟨h1, h2, h3⟩ := listPassTagAppend_specs (f a) ((L.map f).flatten) (.inl x)
      exact Prod.ext h1 (Prod.ext h2 h3)
  | a :: L, .inr y => by
      obtain ⟨h1, h2, h3⟩ :=
        listPassTagAppend_specs (f a) ((L.map f).flatten) (.inr (listPassTagMapFlatten f L y))
      exact Prod.ext h1 (Prod.ext h2 h3)

/-- On any duplicate-free list `L : List α`, `ListBindTag g L ≃ Σ x : {a : α // a ∈ L}, g x.1`. -/
def listBindSubtypeEquiv {α : Type} [DecidableEq α] (g : α → Type) :
    ∀ {L : List α}, L.Nodup → (ListBindTag g L ≃ Σ x : {a : α // a ∈ L}, g x.1)
  | [], _ =>
    { toFun := PEmpty.elim
      invFun := fun x => False.elim (List.not_mem_nil x.1.2)
      left_inv := fun x => x.elim
      right_inv := fun x => False.elim (List.not_mem_nil x.1.2) }
  | a :: L, hnd =>
    let ha_not := (List.nodup_cons.mp hnd).1
    let hndL := (List.nodup_cons.mp hnd).2
    let ih := listBindSubtypeEquiv g hndL
    { toFun := fun z =>
        match z with
        | .inl ga => ⟨⟨a, List.mem_cons_self ..⟩, ga⟩
        | .inr rest =>
            let ⟨⟨x, hx⟩, gx⟩ := ih rest
            ⟨⟨x, List.mem_cons_of_mem a hx⟩, gx⟩
      invFun := fun ⟨⟨x, hx⟩, gx⟩ =>
        if hxa : x = a then
          .inl (hxa ▸ gx)
        else
          .inr (ih.symm ⟨⟨x, (List.mem_cons.mp hx).resolve_left hxa⟩, gx⟩)
      left_inv := fun z => by
        cases z with
        | inl ga => simp; rfl
        | inr rest =>
          rcases hrest : ih rest with ⟨⟨x, hx⟩, gx⟩
          have hne : x ≠ a := fun h => ha_not (h ▸ hx)
          dsimp only
          rw [hrest]
          simp only [hne, ↓reduceDIte]
          congr 1
          rw [← hrest, Equiv.symm_apply_apply]
      right_inv := fun ⟨⟨x, hx⟩, gx⟩ => by
        by_cases hxa : x = a
        · subst hxa; simp
        · simp only [hxa, ↓reduceDIte]; erw [ih.apply_symm_apply] }

/-- Recursive `pmap` tag equivalence on a duplicate-free list. -/
def listPassTagPmapSubtype {K ι P Q α : Type} [Field K] [NumberField K] [DecidableEq α]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (P_pred : α → Prop) (f : ∀ x, P_pred x → Pass K ι p t) :
    ∀ (L : List α) (hnd : L.Nodup) (hL : ∀ x ∈ L, P_pred x),
      (Σ x : {a : α // a ∈ L}, PassNewTag (f x.1 (hL x.1 x.2))) ≃ ListPassTag (L.pmap f hL)
  | [], _, _ =>
    { toFun := fun x => False.elim (List.not_mem_nil x.1.2)
      invFun := PEmpty.elim
      left_inv := fun x => False.elim (List.not_mem_nil x.1.2)
      right_inv := fun x => x.elim }
  | a :: L, hnd, hL =>
    let ha_not := (List.nodup_cons.mp hnd).1
    let hndL := (List.nodup_cons.mp hnd).2
    let hL' : ∀ x ∈ L, P_pred x := fun x hx => hL x (List.mem_cons_of_mem a hx)
    let ih := listPassTagPmapSubtype P_pred f L hndL hL'
    { toFun := fun ⟨⟨x, hx⟩, b⟩ =>
        if hxa : x = a then
          .inl (passNewTagCast (by subst hxa; rfl) b)
        else
          have hxL : x ∈ L := (List.mem_cons.mp hx).resolve_left hxa
          .inr (ih ⟨⟨x, hxL⟩, b⟩)
      invFun := fun z =>
        match z with
        | .inl b => ⟨⟨a, List.mem_cons_self ..⟩, b⟩
        | .inr rest =>
            let ⟨⟨x, hxL⟩, b⟩ := ih.symm rest
            ⟨⟨x, List.mem_cons_of_mem a hxL⟩, b⟩
      left_inv := fun ⟨⟨x, hx⟩, b⟩ => by
        by_cases hxa : x = a
        · subst hxa; simp [passNewTagCast]
        · simp only [hxa, ↓reduceDIte]; erw [ih.symm_apply_apply]
      right_inv := fun z => by
        cases z with
        | inl b => simp [passNewTagCast]; rfl
        | inr rest =>
          rcases hrest : ih.symm rest with ⟨⟨x, hxL⟩, b⟩
          have hne : x ≠ a := fun h => ha_not (h ▸ hxL)
          dsimp only
          rw [hrest]
          simp only [hne, ↓reduceDIte]
          congr 1
          rw [← hrest, Equiv.apply_symm_apply] }

private theorem evalEquiv {A B : Type} (f : A → B) (g : B → A)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) (x : A) :
    (Equiv.mk f g hl hr) x = f x := rfl

theorem listPassTagPmapSubtype_specs {K ι P Q α : Type} [Field K] [NumberField K] [DecidableEq α]
    {t : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    (P_pred : α → Prop) (f : ∀ x, P_pred x → Pass K ι p t)
    (L : List α) (hnd : L.Nodup) (hL : ∀ x ∈ L, P_pred x)
    (z : Σ x : {a : α // a ∈ L}, PassNewTag (f x.1 (hL x.1 x.2))) :
    listPassKey (L.pmap f hL) (listPassTagPmapSubtype P_pred f L hnd hL z) =
      passNewKey (f z.1.1 (hL z.1.1 z.1.2)) z.2 ∧
    listPassAct (L.pmap f hL) (listPassTagPmapSubtype P_pred f L hnd hL z) =
      passNewAct (f z.1.1 (hL z.1.1 z.1.2)) z.2 ∧
    listPassBand (L.pmap f hL) (listPassTagPmapSubtype P_pred f L hnd hL z) =
      passNewBand (f z.1.1 (hL z.1.1 z.1.2)) z.2 := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil z.1.2)
  | cons a L ih =>
    rcases z with ⟨⟨x, hx⟩, b⟩
    obtain ⟨ha_not, hndL⟩ := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa
      have hh : listPassTagPmapSubtype P_pred f (x :: L) hnd hL ⟨⟨x,hx⟩,b⟩ = Sum.inl b := by
        rw [listPassTagPmapSubtype]
        dsimp only
        erw [evalEquiv]
        simp [passNewTagCast]; rfl
      rw [hh]
      exact ⟨rfl,rfl,rfl⟩
    · have hxL : x ∈ L := (List.mem_cons.mp hx).resolve_left hxa
      simp only [listPassTagPmapSubtype, evalEquiv, hxa, ↓reduceDIte, listPassKey, listPassAct, listPassBand,
        Sum.elim_inr]
      exact ih hndL (fun y hy => hL y (List.mem_cons_of_mem a hy)) ⟨⟨x, hxL⟩, b⟩

end
end Erdos137.FinalSheetAssembly

#print axioms Erdos137.FinalSheetAssembly.passNewTagCast_key
#print axioms Erdos137.FinalSheetAssembly.passNewTagCast_act
#print axioms Erdos137.FinalSheetAssembly.passNewTagCast_band
#print axioms Erdos137.FinalSheetAssembly.playTagsEquiv_key
#print axioms Erdos137.FinalSheetAssembly.playTagsEquiv_act
#print axioms Erdos137.FinalSheetAssembly.playTagsEquiv_bands
#print axioms Erdos137.FinalSheetAssembly.playTagsEquiv_top
#print axioms Erdos137.FinalSheetAssembly.emptyPlayTagsEquiv_specs
#print axioms Erdos137.FinalSheetAssembly.listPassTagAppend_specs
#print axioms Erdos137.FinalSheetAssembly.listPassTagCast_specs
#print axioms Erdos137.FinalSheetAssembly.listPassTagMapFlatten_specs
#print axioms Erdos137.FinalSheetAssembly.listPassTagPmapSubtype_specs
