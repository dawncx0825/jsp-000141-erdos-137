import GeomTariffCancel
import OAI.NumberTheory.Beal.WindowPrice.Solo

/- Adapted from OpenAI math d8a83e95 (Apache 2.0),
   OAI/NumberTheory/Beal/WindowPrice/Solo.lean.
   Keep the sums of arbitrary functions of the exact window triples.
   A match alone remembers the fee and data read, which do not state
   the denominator identity needed before the product formula. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus WindowPrice.Mux Finset Joint Real
open scoped Classical BigOperators
variable {K X D : Type} [Field K] [NumberField K] {A : Env X} {κ : ℝ}

def weigh (f : Win K A → Band → ℝ → ℝ) : Test K A →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch =>
    match ch.1 with
    | .tap _ => 0
    | .win w B => f w B ch.2)

omit [NumberField K] in
@[simp] theorem weigh_tap (f : Win K A → Band → ℝ → ℝ) (a : Tap K A) (h : ℝ) :
    weigh f (Test.tap a h) = 0 := by simp [weigh,Test.tap,Test.run]

omit [NumberField K] in
@[simp] theorem weigh_win (f : Win K A → Band → ℝ → ℝ) (w : Win K A) (B : Band) (h : ℝ) :
    weigh f (Test.win w B h) = f w B h := by simp [weigh,Test.win,Test.run]

structure Exact [Finite X] [Nonempty X] [Fintype D] (P : Mux K A Unit D 1)
    (t : Test K A) : Prop extends P.Match t where
  weights (f : Win K A → Band → ℝ → ℝ) :
    ∑ i, f (P.win i) (P.base i) (P.top i 0) = weigh f t

theorem literal [Finite X] [Nonempty X] (t : Test K A) (ht : t.Literal) :
    ∃ (D : Type) (_ : Fintype D) (P : Mux K A Unit D 1), Exact P t := by
  induction t using Test.induct2 with
  | zero =>
    refine ⟨Empty, inferInstance, solo 0 Empty.elim Empty.elim Empty.elim, ?_⟩
    constructor
    · constructor <;> simp [windows, solo]
    · simp
  | tap a h =>
    obtain ⟨hm, hj⟩ := ht a h (by simp [Test.tap, Test.run])
    have : NeZero a.m := ⟨hm⟩
    refine ⟨Empty, inferInstance,
      solo (TapList.ask (fun x => modO a.m (a.x x)) h) Empty.elim Empty.elim Empty.elim,
      ⟨by simp, by simp, ?_⟩, by simp⟩
    intro v κ L g d
    simp [windows, solo, Tap.read, Read.tapMod_ne_zero, hj]
    exact Probe.read_tap (.of_forall fun _ => a.typed.post (modO _)) _
  | win w B h =>
    refine ⟨Unit, inferInstance, solo 0 (fun _ => w) (fun _ => B) (fun _ => h), ?_⟩
    constructor
    · constructor <;> simp [windows, solo]
    · simp [solo]
  | add t t' ih ih' =>
    obtain ⟨D, _, P, hP⟩ := ih (fun a d h => ht a d (by simp [h]))
    obtain ⟨D', _, Q, hQ⟩ := ih' (fun a d h => ht a d (by simp [h]))
    let R := solo (P.tap () + Q.tap ()) (Sum.elim P.win Q.win)
      (Sum.elim P.base Q.base)
      (Sum.elim (fun i => P.top i 0) (fun i => Q.top i 0))
    refine ⟨D ⊕ D', inferInstance, R, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨hp, hq⟩ := (Test.all_add ..).mp hp
      rintro (i | i)
      · exact hP.win p hp i
      · exact hQ.win p hq i
    · rw [Fintype.sum_sum_type, map_add, ← hP.fee, ← hQ.fee]
      rfl
    · intro v κ L g d
      have e : R.windows g d = P.windows g d + Q.windows g d := by
        unfold windows
        rw [Fintype.sum_sum_type]
        rfl
      rw [map_add, map_add, Test.read_add, hP.read, hQ.read, e, Test.read_add,
        show R.tap () = _ + _ from rfl, map_add, TapList.read_add]
      exact sup_sup_sup_comm ..
    · intro f
      rw [Fintype.sum_sum_type,map_add,← hP.weights,← hQ.weights]
      rfl

def due (v : FinPlace K) (κ : ℝ) (w : Win K A) (B : Band) (_ : ℝ) :=
  w.cut.I.mass * B.width * (κ * -log (v.abv w.d))

theorem pure_zero (v : FinPlace K) (κ : ℝ) (t : Test K A) (hp : t.Pure) :
    weigh (due v κ) t = 0 := by
  induction t using Test.induct2 with
  | zero => exact map_zero _
  | tap a h => exact weigh_tap ..
  | win w B h =>
    have hw : w.d = 1 := (hp w B h (by simp [Test.win,Test.run])).1
    simp [due,hw]
  | add a b ha hb =>
    obtain ⟨pa,pb⟩ := (Test.all_add ..).mp hp
    rw [map_add,ha pa,hb pb,zero_add]

theorem due_eval (v : FinPlace K) (hk : 0 < κ) (t : Test K A) (hp : t.Pure)
    (Y : Rows K A) : weigh (due v κ) (t + Y.test hk) = Y.finiteDebt v := by
  rw [map_add,pure_zero v κ t hp,zero_add,Rows.test,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [weigh_win]
  simp only [due,Rows.weight,Band.width,Band.lo_scale,Band.hi_scale]
  have := (Y.D i).pos
  have := (Y.D i).hi_pos
  field_simp

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.literal
#print axioms Erdos137.Relative.Multiplex.due_eval
