import UpFinalDirect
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
variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
  {A : Arrangement hζ V U fee D}
  {o : Option (Whole m k) → ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}


variable (P : Assembly W A G s)
  (c : Z → Cut) (hc : ∀ j, (c j).J = P.J)
  (b : Z → Whole m k → P.B.J × Fin (Calendar.batch G) → 𝓞 E)
  (f : P.Y₁ → Z × ((GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) → 𝓞 E) (hf : P.A₁.Typed P.J f)
set_option quotPrecheck false

def liveColumns (j : Z) : ((GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) → P.signals.S → 𝓞 E := fun col => match col with
  | .inl (.inl l) => mix P.B P.F (extraStage P.B P.F P.Y P.A₁) l (b j l)
  | .inl (.inr i) => fun x => f x.2 (j,.inl (.inr i))
  | .inr i => fun x => f x.2 (j,.inr i)

include hf hc in
theorem liveColumns_typed (j : Z) (l : (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) :
    P.signals.env.Typed (c j).J (liveColumns P b f j l) := by
  rw [hc]
  rcases l with (l|l)|l
  · exact mix_typed P.B P.F (extraStage P.B P.F P.Y P.A₁) l (b j l)
  · intro x y h; exact congrFun (hf h.2) (j,.inl (.inr l))
  · intro x y h; exact congrFun (hf h.2) (j,.inr l)

variable (d : Z → ℝ) (hp : ∀ j, 0 ≤ d j) (p : Pace o top R 1)
  (hsc : 0 < P.s) (hcap : ∀ j, d j + R ≤ P.T)
  (hm : (∑ j, (c j).J.mass) = P.B.scale) (T : Finset (FinPlace E))
  {Y₂ : Type} [Finite Y₂] [Nonempty Y₂] (A₂ : Env Y₂) (base : Test E A₂) (hb : base.Pure)
  (z : Z → Y₂ → ((GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) → 𝓞 E) (hz : ∀ j, A₂.Typed (c j).J (z j))

set_option maxHeartbeats 2200000 in
def directRun : StageRun W A o Z G N s top R where
  p := P
  B :=
    { c := c
      Φ := fun j => rowMap (liveColumns P b f j)
      typed := fun j _ => (rowMap_typed _ (liveColumns_typed P c hc b f hf j) _).mono (c j).le
      top := fun j l => d j + top l
      pos := fun j l => add_nonneg (hp j) (le_trans (by norm_num) (p.lo l)) }
  ht := fun j _ => (rowMap_typed _ (liveColumns_typed P c hc b f hf j) _).mono (c j).le
  d := d
  near := fun _ _ => rfl
  pos := hp
  cap := hcap
  pace := p
  places := T
  scale := hsc
  aligned := hc
  mass := hm
  b := b
  mixes := fun j l => by
    rw [← StageRun.graphBasis_eq]
    exact rowMap_single (liveColumns P b f j) (.inl (.inl l))
  Y₂ := Y₂
  A₂ := A₂
  base := base
  pure := hb
  z := z
  hz := fun j => (hz j).mono (c j).le

local notation "run₀" => directRun P c hc b f hf d hp p hsc hcap hm T A₂ base hb z hz

set_option maxHeartbeats 1700000 in
def directInput [NeZero s]
    (ht : ∀ (v : FinPlace E) (L : ScaledModel v P.signals.κ),
      (tray hf s P.T).read L ≤ P.U₁.read L) : (run₀).Input := by
  refine literal_input_le _ (ρ:=Z × ((GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))) (a₁:=f) hf ht (fun j l => (j,l)) ?_
  intro x j l hl
  unfold boardValues
  change rowMap (liveColumns P b f j) _ x = _
  suffices hs : ∀ inst : DecidableEq (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)), letI := inst
      rowMap (liveColumns P b f j) (Pi.single l 1) x = f x.2 (j,l) from hs _
  intro inst
  letI := inst
  rw [rowMap_single]
  rcases l with (l|l)|l
  · exact (hl l rfl).elim
  · rfl
  · rfl
end
end Erdos137.FinalStage
open Erdos137.FinalStage
#print axioms directRun
#print axioms directInput
