import PriceOldEntry
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.Scalar.Frame.Cold.Prior
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
variable [IsGalois ℚ E] [IsTotallyComplex E] {M : ℕ} [NeZero M] {ζ : E}
  {hζ : IsPrimitiveRoot ζ M} {t : ℝ} {V U : I → Actual E} {fee : I → ℝ}
  {D : ∀ i, LeafData hζ t X Z (V i) (fee i)} {A : Arrangement hζ V U fee D}
namespace Assembly
variable {P : WindowPrice.System E} {N : ℕ} (p : Assembly P A G N)
local notation "B" => p.B
local notation "F" => p.F
local notation "Y" => p.Y
local notation "S" => loaded p.B p.F p.Y p.flatY

def retained := ((S).scheduledPlan hζ V U fee D A (auxiliary B F Y p.flatY +
  (show Test E (S).env from rawPrefix B F Y N p.T))).test

def present := ((S).scheduledPlan hζ V U fee D A
  (primaryAux B F Y p.flatY 0 p.tracks p.old N p.T)).test

def oldCost := archivedCost p.tracks p.old

set_option maxHeartbeats 1600000 in
theorem retained_upper [NeZero N] :
    P.C.cost p.retained ≤ (((F).work.join Y).base + ((F).work.join Y).err +
      entryBudget B p.J p.T N + edgeBill B hζ V U fee D A) + markerBudget hζ V fee D B := by
  let Q : Test E (S).env := rawPrefix B F Y N p.T
  let R := auxiliary B F Y p.flatY + Q
  have h := residual_upper B F Y p.flatY hζ V U fee D A P Q p.hb
    (old_entries B F Y p.ht N)
  have h' := P.C_transfer.cost_le_of_ub ((cold_windows (S) hζ V U fee D A
    (v:=P.v₀) p.hb).above (((S).scheduledPlan hζ V U fee D A R).rest))
  rw [add_zero] at h'
  rw [retained,test_edges]
  rw [rest_edges] at h h'
  exact h'.trans (add_le_add_left h _)

set_option maxHeartbeats 2800000 in
theorem remove_old [NeZero N] (lower : Lower E) :
    P.C.cost p.retained + p.oldCost ≤ P.C.cost p.present + p.errors := by
  have hi := matched_inside B hζ V U fee D A (fun i => trim (p.tracks i) (p.core i))
    p.oldᶜ p.labels p.matched
  have he := matched_total B hζ V U fee D A (fun i => trim (p.tracks i) (p.core i))
    p.oldᶜ p.labels p.matched
  have ht := trim_recovers B F Y p.flatY hζ V U fee D A P 0 p.tracks p.old p.core
    p.enlarged_band hi
  have hc := prior_recover B F Y p.flatY hζ V U fee D A P _ _ p.T N ht
  have h₀ := loaded_calibration B F Y p.flatY P _ _ p.ε p.δ p.T N lower p.journey p.code
    p.φ p.surj p.mod_eq p.ht p.coded p.start
  have h₁ : ((F).work.join Y).base + archivedCost p.tracks univ + entryBudget B p.J p.T N ≤
      P.C.cost p.present + (archivedCost p.tracks p.oldᶜ -
        markerBudget hζ V fee D B) + p.ε + p.δ := by
    rw [he] at hc
    exact h₀.trans (add_le_add_left (add_le_add_left hc _) _)
  unfold oldCost errors
  linarith only [p.retained_upper,h₁,archivedCost_add p.tracks p.old]

end Assembly
end
end Erdos137.Price
#print axioms Erdos137.Price.Assembly.remove_old
