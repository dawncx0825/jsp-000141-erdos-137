import PricePriorResidual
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
open Erdos137.Scalar.Frame.Cold.Prior

set_option maxHeartbeats 1600000 in
theorem prior_cold
    (L : Test E B.env) (c ε δ T : ℝ) (N : ℕ) [NeZero N]
    (lower : Lower E) {R₀ Q : Type} [Fintype R₀] [AddCommGroup Q] [Finite Q]
    {r : R₀ → Query E (B.J × I → Vec E (batch G)) J}
    {u : Page E (B.J × I) (batch G) J}
    (hj : Journey P r u (page F L c) δ)
    (code : (B.J × I → Vec E (batch G)) → Q)
    (φ : Q →+ ((B.J × I) × Fin (batch G) → ModO E N))
    (hp : Function.Surjective φ)
    (he : ∀ z i, φ (code z) i = modO N (Prior.flat z i))
    (ht : 0 ≤ T) (hc : Coded code r T)
    (h₀ : J.mass*T*log (Nat.card Q) ≤ u.net P r + ε)
    {b d ρ : ℝ} (hh : 0 ≤ B.H) (hr : WarmUB P.v₀ 0 R 0 b)
    (hl : WarmUB P.v₀ 0 (show Test E (S).env from (L.pull F.work.loc).pull Y.loc)
        (R + baseWindows hζ V U fee D A (S) B.H) d)
    (hb : b + markerBudget hζ V fee D B ≤ c + ρ) :
    let aux := auxiliary B F Y hY + R
    let prior := ((S).scheduledPlan hζ V U fee D A (aux +
      (show Test E (S).env from rawPrefix B F Y N T))).test
    let residual := ((S).scheduledPlan hζ V U fee D A aux).rest
    P.C.cost residual + (markerBudget hζ V fee D B + entryBudget B J T N) ≤
      P.C.cost prior + (ε + δ + (F.work.join Y).err + edgeBill B hζ V U fee D A + ρ + d) := by
  intro aux prior residual
  have h₁ := loaded_calibration B F Y hY P L c ε δ T N lower hj code φ hp he ht hc h₀
  have h₂ := prior_recover B F Y hY hζ V U fee D A P R L T N hl
  have h₃ := residual_upper B F Y hY hζ V U fee D A P R hh hr
  have h₄ : (F.work.join Y).base + c + entryBudget B J T N ≤
      P.C.cost prior + d + ε + δ := h₁.trans (add_le_add_left (add_le_add_left h₂ _) _)
  change P.C.cost residual ≤ _ at h₃
  linarith only [h₃,h₄,hb]

end
end Erdos137.Price
#print axioms Erdos137.Price.prior_cold
