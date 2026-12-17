import PriceOldCold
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


omit [IsTotallyComplex E] in
theorem retained_pure : p.retained.Pure := by
  have hx : (rawPrefix B F Y N p.T).Taps := by simp [rawPrefix,typedPrefix,Test.Taps]
  apply Erdos137.Relative.Joint.Rows.pure_group
  unfold Signals.scheduledPlan nowPlan pool
  exact catalog_pure _ _ _ _ ((Test.all_add ..).mpr
    ⟨(aux_taps B F Y p.flatY).pure,hx.pure⟩)

theorem present_split :
    p.present = p.retained +
      (show Test E (S).env from ((archived p.tracks p.old).pull (F).work.loc).pull (Y).loc) := by
  unfold present retained
  rw [test_edges,test_edges]
  unfold primaryAux priorAux priorTail
  rw [add_zero]
  ac_rfl

variable {v : FinPlace E} {s gain : ℝ}

set_option maxHeartbeats 1500000 in
theorem old_warm
    (hw : WarmUB v (B).κ ((archived p.tracks p.old).scale s)
      (baseWindows hζ V U fee D A B (s*(B).H)) (s*p.oldCost - gain)) :
    WarmUB v (B).κ (p.present.scale s) (p.retained.scale s) (s*p.oldCost - gain) := by
  have h := ((hw.pull (F).work.loc).pull (Y).loc)
  have hl : ((baseWindows hζ V U fee D A B (s*(B).H)).pull (F).work.loc).pull (Y).loc =
      baseWindows hζ V U fee D A (S) (s*(B).H) := by
    simp only [baseWindows,leafPool,leafWindows,Test.win,map_sum,Test.pull_run]
    rfl
  rw [hl,Test.pull_scale,Test.pull_scale] at h
  rw [p.present_split,map_add]
  intro L
  rw [Test.read_add]
  have hl' : (baseWindows hζ V U fee D A (S) (s*(B).H)).read L ≤ (p.retained.scale s).read L := by
    rw [retained,scheduled_split,Test.read_add]
    exact le_sup_right
  have hh := ((h L).mono le_rfl hl').sup_left ((p.retained.scale s).read L)
  exact hh.mono le_rfl (sup_le le_rfl le_rfl)

set_option maxHeartbeats 1400000 in
theorem old_pay [NeZero N] (lower : Lower E) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hw : WarmUB v (B).κ ((archived p.tracks p.old).scale s)
      (baseWindows hζ V U fee D A B (s*(B).H)) (s*p.oldCost - gain))
    {Q : Test E p.signals.env} {b : ℝ} (hq : Q.Pure) (hr : WarmUB P.v₀ 0 Q 0 b) :
    let T := (p.signals.scheduledPlan hζ V U fee D A (p.aux Q)).test
    gain - s*(p.errors+b) ≤ P.C.cost T - (P.W v (B).κ).cost T := by
  dsimp only [aux,signals]
  erw [full_plan B F Y p.flatY hζ V U fee D A 0 p.tracks p.old N p.T p.U₁ Q]
  exact reduced_loss P (B).hk hs (side_pure p.U₁ Q p.retained_pure p.pureY hq)
    (side_cold p.U₁ Q P (p.remove_old lower) hr)
    (side_warm p.U₁ Q (p.old_warm hw))
end Assembly
end
end Erdos137.Price
#print axioms Erdos137.Price.Assembly.old_pay
