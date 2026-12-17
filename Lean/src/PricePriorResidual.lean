import PricePriorEdges
import PricePriorJourney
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
local notation "S" => loaded B F Y hY
variable (P : WindowPrice.System E) (R : Test E (loaded B F Y hY).env)

omit [IsTotallyComplex E] in
theorem residual_upper {r : ℝ} (hh : 0 ≤ B.H) (hr : WarmUB P.v₀ 0 R 0 r) :
    P.C.cost (((S).scheduledPlan hζ V U fee D A (auxiliary B F Y hY + R)).rest) ≤
      (F.work.join Y).base + (F.work.join Y).err + r + edgeBill B hζ V U fee D A := by
  have h₁ := P.C_transfer.cost_le_of_ub (hr.above (auxiliary B F Y hY))
  have h₂ := P.C_transfer.cost_le_of_ub ((cold_edges (S) hζ V U fee D A P.v₀ hh).above
    (auxiliary B F Y hY + R))
  rw [add_zero] at h₁ h₂
  rw [rest_edges]
  exact h₂.trans (add_le_add_left (h₁.trans (add_le_add_left
    (stage_upper P (F.work.join Y)) _)) _)

set_option maxHeartbeats 1500000 in
theorem prior_recover (L : Test E B.env) (T : ℝ) (N : ℕ) {r : ℝ}
    (hl : WarmUB P.v₀ 0 (show Test E (S).env from (L.pull F.work.loc).pull Y.loc)
        (R + baseWindows hζ V U fee D A (S) B.H) r) :
    P.C.cost ((L.pull F.work.loc).pull Y.loc +
      (show Test E Y.env from auxiliary B F Y hY) + rawPrefix B F Y N T) ≤
    P.C.cost (((S).scheduledPlan hζ V U fee D A ((auxiliary B F Y hY + R) +
      (show Test E (S).env from rawPrefix B F Y N T))).test) + r := by
  let Q : Test E (S).env := rawPrefix B F Y N T
  let a := auxiliary B F Y hY
  let U₁ : Test E (S).env := (L.pull F.work.loc).pull Y.loc
  let w := baseWindows hζ V U fee D A (S) B.H
  have h := P.C_transfer.cost_le_of_ub (hl.above (a + Q))
  have h' : (a + Q) + (R + w) ≤ a + R + Q + edges (S) hζ V U fee D A + w := by
    rw [show a + Q + (R + w) = a + R + Q + w by ac_rfl]
    exact add_le_add_left le_self_add _
  rw [test_edges]
  change P.C.cost (U₁ + a + Q) ≤ _
  rw [show U₁ + a + Q = a + Q + U₁ by ac_rfl]
  exact h.trans (add_le_add_left (P.C_transfer.cost_mono h') _)
end
end Erdos137.Price
#print axioms Erdos137.Price.residual_upper
#print axioms Erdos137.Price.prior_recover
