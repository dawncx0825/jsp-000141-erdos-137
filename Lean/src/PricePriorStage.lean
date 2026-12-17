import PricePriorSaving
import ScalarFramePriorLevel
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles

variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X] {A : Env X}
  (P : WindowPrice.System E) (Y : Stage E A)

theorem stage_lower (T : Test E A) :
    P.C.cost T + Y.base ≤ P.C.cost (T.pull Y.loc + Y.aux) := by
  have h := P.C_transfer
  transfer_price h
  intro L
  reduce_test_cost L
  have hY := (Y.balance L zero_le_one (T.read L)).1
  rw [one_mul, Test.scale_one] at hY
  rw [Test.read_add, Test.read_pull]
  exact hY

theorem stage_upper : P.C.cost Y.aux ≤ Y.base + Y.err := by
  have h := P.C_transfer
  transfer_price h
  intro L
  reduce_test_cost L
  have hY := (Y.balance L zero_le_one ⊥).2
  rw [one_mul,Test.scale_one,Read.comap_bot (.of_forall fun _ => Y.loc),bot_sup_eq] at hY
  simpa using hY

variable {ι : Type} [Fintype ι] {J : Sector} {x : X → ι → 𝓞 E} (hx : A.Typed J x)

theorem cold_tray_zero (T R : Test E A) :
    P.C.cost (T + Prior.tray hx 0 0 + R) ≤ P.C.cost (T + R) := by
  refine P.C_transfer.cost_le fun L => ?_
  rw [Test.read_add, Test.read_add, Test.read_add]
  refine sup_le_sup (sup_le le_rfl ?_) le_rfl
  rw [Prior.tray,Test.read_sum]
  refine Finset.sup_le fun j _ => Read.le_iff.mpr fun W z hz => ?_
  rw [Test.read_tap,Tap.sees_read]
  have ha := hz.assigns
  have h₀ := ha.zero.map (fun _ a => x a j)
  refine ⟨ha,World.hasTapMod_of_at (a:=0) (ha.typed (.of_forall fun _ =>
    hx.post (fun g => g j))) h₀ ?_ (by simp)⟩
  simpa using h₀
end
end Erdos137.Price
#print axioms Erdos137.Price.stage_lower
#print axioms Erdos137.Price.stage_upper
#print axioms Erdos137.Price.cold_tray_zero
