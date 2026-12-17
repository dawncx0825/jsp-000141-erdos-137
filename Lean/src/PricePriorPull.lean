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
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G) {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Z → Sector}
  {J : Sector} (F : Group B e H f J) (Y : Stage E F.work.env) (hY : Y.Flat)
variable [IsGalois ℚ E] [IsTotallyComplex E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)

set_option maxHeartbeats 1100000 in
omit [IsTotallyComplex E] in
theorem stage_plan (Z' : Stage E B.env) (hZ : Z'.Flat) (T : Test E B.env) :
    ((B.scheduledPlan hζ V U fee D A T).test).pull Z'.loc =
      ((Shadow.lift B Z' hZ).scheduledPlan hζ V U fee D A (T.pull Z'.loc)).test := by
  simp only [Signals.scheduledPlan,nowPlan,pool,Plan.test,catalog,edgeTest,Padding.extra,
    Batch.test,Test.win,map_add,map_sum,Test.pull_run]
  rfl

variable {Y₂ : Type} [Finite Y₂] [Nonempty Y₂] (C : Env Y₂)
def extraStage := Y.join (freeProd Y.env C E)

omit [IsTotallyComplex E] [IsGalois ℚ E] in
include hY in
theorem extraFlat : (extraStage B F Y C).Flat := hY.comp (freeProd_flat ..)

def extraSignals := loaded B F (extraStage B F Y C) (extraFlat B F Y hY C)

local notation "S" => loaded B F Y hY
local notation "S₂" => extraSignals B F Y hY C

set_option maxHeartbeats 1000000 in
omit [IsTotallyComplex E] in
theorem extra_plan (T : Test E (S).env) (R : Test E (S₂).env) :
    ((S₂).scheduledPlan hζ V U fee D A
      ((show Test E (S₂).env from T.pull (Env.local_fst (B:=C))) + R)).test =
    (show Test E (S₂).env from (((S).scheduledPlan hζ V U fee D A T).test).pull
      (Env.local_fst (B:=C))) + R := by
  rw [plan_plus]
  exact congrArg (· + R)
    (stage_plan (S) hζ V U fee D A (freeProd (S).env C E) (freeProd_flat ..) T).symm

end
end Erdos137.Price
#print axioms Erdos137.Price.extra_plan
