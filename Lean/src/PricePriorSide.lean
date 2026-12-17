import PricePriorFree
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X Y : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Finite Y] [Nonempty Y] {A : Env X} {B : Env Y}
  {T R : Test E A} (U : Test E B) (Q : Test E (A.prod B))

def withSide (T : Test E A) := T.pull Env.local_fst + (U.pull Env.local_snd + Q)

omit [NumberField E] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem side_pure (hr : R.Pure) (hu : U.Pure) (hq : Q.Pure) :
    (withSide U Q R).Pure :=
  (Test.all_add ..).mpr ⟨pure_comap hr _,(Test.all_add ..).mpr ⟨pure_comap hu _,hq⟩⟩

theorem side_cold (P : WindowPrice.System E) {b d δ : ℝ}
    (hc : P.C.cost R + d ≤ P.C.cost T + δ)
    (hq : WarmUB P.v₀ 0 Q 0 b) :
    P.C.cost (withSide U Q R) + d ≤ P.C.cost (withSide U Q T) + (δ+b) := by
  unfold withSide
  rw [← add_assoc,← add_assoc (T.pull Env.local_fst)]
  have h₁ := P.C_transfer.cost_le_of_ub (hq.above (R.pull Env.local_fst + U.pull Env.local_snd))
  rw [add_zero,P.C_transfer.cost_prod] at h₁
  have h₂ : P.C.cost T + P.C.cost U ≤ P.C.cost (T.pull Env.local_fst + U.pull Env.local_snd + Q) :=
    (P.C_transfer.cost_prod T U).symm.le.trans (P.C_transfer.cost_mono le_self_add)
  linarith only [h₁,h₂,hc]

theorem side_warm {v : FinPlace E} {κ s w : ℝ}
    (hw : WarmUB v κ (T.scale s) (R.scale s) w) :
    WarmUB v κ ((withSide U Q T).scale s) ((withSide U Q R).scale s) w := by
  simp only [withSide,map_add,← Test.pull_scale]
  exact (hw.pull Env.local_fst).supplement

end
end Erdos137.Price
#print axioms Erdos137.Price.side_cold
#print axioms Erdos137.Price.side_warm
