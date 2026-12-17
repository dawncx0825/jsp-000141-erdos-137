import PricePriorTray
import PricePriorStage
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
open Erdos137.Scalar.Frame.Cold.Prior
variable [IsGalois ℚ E] (P : WindowPrice.System E)

set_option maxHeartbeats 1300000 in
theorem loaded_calibration (M : Test E B.env) (c ε δ T : ℝ) (N : ℕ) [NeZero N]
    (lower : Lower E) {R L : Type} [Fintype R] [AddCommGroup L] [Finite L]
    {r : R → Query E (B.J × I → Vec E (batch G)) J}
    {u : Page E (B.J × I) (batch G) J}
    (hj : Journey P r u (page F M c) δ)
    (code : (B.J × I → Vec E (batch G)) → L)
    (φ : L →+ ((B.J × I) × Fin (batch G) → ModO E N))
    (hp : Function.Surjective φ)
    (he : ∀ z i, φ (code z) i = modO N (Prior.flat z i))
    (ht : 0 ≤ T) (hc : Coded code r T)
    (h₀ : J.mass*T*log (Nat.card L) ≤ u.net P r + ε) :
    (F.work.join Y).base + c + entryBudget B J T N ≤
      P.C.cost ((M.pull F.work.loc).pull Y.loc + (show Test E Y.env from auxiliary B F Y hY) + rawPrefix B F Y N T)
        + ε + δ := by
  have hh := hj.full lower code φ hp he ht hc h₀
  rw [zero_mul,zero_add,sub_zero,← entry_calibration B N T J] at hh
  unfold Page.calibration at hh
  let a := (page F M c).marker
  let g := (page F M c).typed.post Prior.flat
  have h₁ := cold_tray_zero P g a (tray g N T)
  have h₂ := stage_lower P Y (a + tray g N T)
  have eq : (a + tray g N T).pull Y.loc + Y.aux =
      (M.pull F.work.loc).pull Y.loc + (show Test E Y.env from auxiliary B F Y hY) + rawPrefix B F Y N T := by
    change ((M.pull F.work.loc + F.work.aux) +
        tray ((Prior.vector_typed F).post Prior.flat) N T).pull Y.loc + Y.aux =
      (M.pull F.work.loc).pull Y.loc + (F.work.aux.pull Y.loc + Y.aux) + rawPrefix B F Y N T
    rw [map_add,map_add,raw_tray B F Y]
    ac_rfl
  rw [eq] at h₂
  rw [show (page F M c).base = F.work.base+c from rfl] at hh
  rw [show (F.work.join Y).base = F.work.base+Y.base from rfl]
  change entryBudget B J T N ≤ P.C.cost (a + tray g 0 0 + tray g N T) -
    (F.work.base+c) + ε + δ at hh
  have h₃ := h₁.trans (le_sub_iff_add_le.mpr h₂)
  exact (by linarith only [hh,h₃])

end
end Erdos137.Price
#print axioms Erdos137.Price.loaded_calibration
