import ScalarFrameCarryColumn
import ScalarFramePriorBudgeted
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


variable {K X Y : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {L : ScaledModel v κ} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {N : Env Y}

open Profile

structure Receipt (S : Read L.series (fun _ => A)) where
  stage : Shadow.Stage K A
  Y : Type
  [fiY : Finite Y]
  [neY : Nonempty Y]
  N : Env Y
  field : Forest L N
  extra : Shadow.Stage K N
  pair : stage.Y ≃ extra.Y
  iso : stage.env.IsIso extra.env pair
  shared : Ramp L.series stage.env
  I : Type
  [fi : Fintype I]
  requests : I → Column stage.Y
  shift : ℝ
  pos : 0 ≤ shift
  span : ℝ
  common : ∀ i, (requests i).g.span = span
  paired : ∀ i, (requests i).Paired shared
  start : ((extendRead extra field.observations).comap (B:=fun _ => stage.env)
    (fun _ => pair)).raise shift ≤ (Column.target shared requests).read 0
  finish : (Column.source shared requests).read 0 ≤ (extendRead stage S).raise shift
  upper : ScheduleCost ((Column.source shared requests).read (2*span)) shift
  reverse : ScheduleCost ((Column.target shared requests).read (-span)) shift

attribute [instance] Receipt.fiY Receipt.neY Receipt.fi

namespace Receipt
variable {S : Read L.series (fun _ => A)} (r : Receipt S)

def low := r.field.low + r.extra.base
def bound := 4*r.low - 2*r.reverse.total - r.upper.total - (r.stage.base + r.stage.err)

theorem field_low (sat : Segre.Saturated L.series) :
    Asymptotic.const L.U r.low ≤
      ((extendRead r.extra r.field.observations).comap (B:=fun _ => r.stage.env)
        (fun _ => r.pair)).cost := by
  rw [Read.cost_comap (.of_forall fun _ => r.iso),low,map_add]
  have h := (r.extra.balance L zero_le_one r.field.observations).1
  rw [one_mul,Test.scale_one] at h
  exact (add_le_add (r.field.bound sat) le_rfl).trans h

theorem paid (sat : Segre.Saturated L.series) :
    Asymptotic.const L.U r.bound ≤ S.cost := by
  have h := (r.stage.balance L zero_le_one S).2
  rw [one_mul,Test.scale_one] at h
  rw [bound,map_sub,sub_le_iff_le_add]
  refine le_trans ?_ h
  refine unshifted (Column.source r.shared r.requests) (Column.target r.shared r.requests)
    (s:=r.span) (c:=0) _ _ r.pos (Column.carry _ _ r.paired r.common)
    (r.upper.ceiling r.pos ?_) (r.reverse.ceiling r.pos ?_)
    r.start r.finish (r.field_low sat) <;> simp
end Receipt

variable [Profiles] [Bose] [Degree.SegreTheory]
def Opening (B : WindowPrice.System K) (S : Test K A) (a : ℝ) :=
  ∀ L : ScaledModel B.v₀ 0, ∃ r : Receipt (S.read L), a ≤ r.bound

theorem Opening.price {B : WindowPrice.System K} {S : Test K A} {a : ℝ}
    (h : Opening B S a) : a ≤ B.C.cost S := by
  refine B.C_transfer'.le (.const _) (.cost _) ?_
  rintro ⟨L,hL⟩
  change a ≤ L.testPrice.cost S
  rw [← Asymptotic.const_le (u:=L.U),L.const_testPrice]
  obtain ⟨r,hr⟩ := h L
  exact (Asymptotic.const_le.mpr hr).trans (r.paid (Segre.saturated B L hL))

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
