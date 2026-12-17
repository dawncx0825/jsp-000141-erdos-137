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
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G) {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Z → Sector}
  {J : Sector} (F : Group B e H f J) (Y : Stage E F.work.env) (hY : Y.Flat)

theorem raw_tray (N : ℕ) (T : ℝ) :
    (Prior.tray ((Prior.vector_typed F).post Prior.flat) N T).pull Y.loc =
      rawPrefix B F Y N T := by
  simp only [Prior.tray,rawPrefix,Fintype.sum_prod_type,map_sum,Test.tap,Test.pull_run]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_comm]
  rfl

theorem entry_calibration (N : ℕ) [NeZero N] (T : ℝ) (J : Sector) :
    entryBudget B J T N =
      J.mass * (T * (Fintype.card (B.J × I) * batch G * Module.finrank ℚ E * log N)) := by
  rw [entryBudget,ModO.card,Nat.cast_pow,Real.log_pow]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

variable [IsGalois ℚ E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)

set_option maxHeartbeats 1500000 in
theorem loaded_windows :
    ((baseWindows hζ V U fee D A B B.H).pull F.work.loc).pull Y.loc =
      baseWindows hζ V U fee D A (loaded B F Y hY) B.H := by
  simp only [baseWindows,leafPool,leafWindows,Test.win,map_sum,Test.pull_run]
  rfl
end
end Erdos137.Price
#print axioms Erdos137.Price.raw_tray
#print axioms Erdos137.Price.entry_calibration
#print axioms Erdos137.Price.loaded_windows
