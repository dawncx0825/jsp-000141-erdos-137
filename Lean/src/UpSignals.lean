import UpActualCost
import UpCalendar

namespace Erdos137.Up
open OAI.NumberTheory.Beal Cone WindowPrice NumberField Finset Erdos137.Price
open Erdos137.Relative Erdos137.Relative.Joint Calendar Filter Real
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  (A : Arrangement hζ V U fee D)

structure Signals (I : Type) (E : Type) [Field E] [NumberField E] (X Z G : ℕ) where
  S : Type
  [fin : Finite S]
  [ne : Nonempty S]
  env : Env S
  J : Type
  [enum : Fintype J]
  [inh : Nonempty J]
  κ : ℝ
  hk : 0 < κ
  ω₀ : ℝ
  pos : 0 < ω₀
  ω : MarkIndex J I X Z → ℝ
  dev : ∀ x, |ω x - ω₀| ≤ eps G*ω₀
  C : ∀ x, Current E env (batch G) (ω x)
  H : ℝ
  Y : J → I → Parts X Z → ℝ
  nonneg : ∀ j i l, 0 ≤ Y j i l
  rms : ∀ x, (C x).square ≤ (Y x.1 x.2.1 x.2.2)^2
  W : J → ℝ
  old : J → Parts X Z → ℝ

attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

namespace Signals
variable {G : ℕ} (B : Signals I E X Z G)
def scale := (Fintype.card B.J:ℝ)*batch G*B.ω₀

theorem scale_pos : 0 < B.scale := by
  have hw := B.pos
  have hb := batch_pos G
  unfold scale
  positivity

def scheduledPlan (rest : Test E B.env) :=
  nowPlan hζ V U fee D A B.C B.H (pad G) rest B.hk (batch_pos G) B.nonneg

structure Commands where
  S₀ : Finset (FinPlace E)
  rest : Test E B.env
  pure : rest.Pure
  base : Test E B.env
  reduced : Test E B.env
  localRows : FinPlace E → Test E B.env

variable (cmd : B.Commands)

def read : Reading E where
  X := B.S
  env := B.env
  κ := B.κ
  κ_pos := B.hk
  scale := B.scale
  scale_pos := B.scale_pos
  S := cmd.S₀
  neutral := (B.scheduledPlan hζ V U fee D A cmd.rest).test + cmd.base
  discounted := (B.scheduledPlan hζ V U fee D A cmd.rest).test + cmd.reduced
  flagged v := (B.scheduledPlan hζ V U fee D A cmd.rest).test + cmd.localRows v
  budget := (B.scheduledPlan hζ V U fee D A cmd.rest).budget B.κ loose

def markers : Markers loose (B.read hζ V U fee D A cmd) where
  G := B.scheduledPlan hζ V U fee D A cmd.rest
  pure := catalog_pure _ _ _ _ cmd.pure
  admissible := actual_admissible hζ V U fee D A B.hk (batch_pos G) B.C B.H B.nonneg
    (pad G) cmd.rest B.rms
  budget := le_rfl

theorem read_supplies (P : WindowPrice.System E) (ok : Rows E B.env → Prop)
    (hp : Prepared P (B.markers hζ V U fee D A cmd) ok)
    (ht : ∀ Y, ok Y → Target P loose (B.scheduledPlan hζ V U fee D A cmd.rest) Y B.hk) :
    (B.read hζ V U fee D A cmd).Supplies P :=
  supplies P _ hp ht

end Signals
end
end Erdos137.Up
#print axioms Erdos137.Up.Signals.scale_pos
#print axioms Erdos137.Up.Signals.markers
#print axioms Erdos137.Up.Signals.read_supplies
