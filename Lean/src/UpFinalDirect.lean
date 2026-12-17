import UpFinalOpenVar
import UpFinalStageRun
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.PrimeSplit Erdos137.Scalar.Frame.Cold.Prior
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G)
variable [IsGalois ℚ E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
  {v : FinPlace E} {s : ℝ}
variable {hζ V U fee D A}
open Erdos137.FinalOpen Erdos137.Scalar.Frame.Cold.Prior.Carry
namespace Sheet
variable (S : Sheet A G) (F : Group S.B S.e S.H S.f S.J)
    (W : WindowPrice.System E)
    {T : Finset (FinPlace E)} {v₀ : FinPlace E} {I₀ : Type} [Fintype I₀]
    {Z₀ d : ℕ} {C ε : ℝ}
    (K : Pool.Kit T v₀ I₀ Z₀ (batch G) d C ε)
    (a b : S.B.J × I → ℕ)
    {N : ℕ} (hm : ∀ q j, N ∣ varUMod K a b q j)
    {Y : Type} [Finite Y] [Nonempty Y] {A₁ : Env Y}
    (U₁ : Test E A₁) (hU : U₁.Pure)

def livePage := page F (Track.archive S.track) (archivedCost S.track univ)
def liveTests := varAsk E (S.B.J × I) (batch G) S.J (varUMod K a b) ((G:ℝ)^250)

/-- Positive part of the actual deficit at the live page. -/
def deficit := max 0 (S.J.mass * (G:ℝ)^250 *
    (∑ q, K.ctx.logSize (poolKit_fullExtent K (a q) (b q))) -
      (S.livePage F).net W (S.liveTests K a b))

set_option maxHeartbeats 2500000 in
def direct : Assembly W A G N where
  B := S.B
  e := S.e
  H := S.H
  f := S.f
  J := S.J
  F := F
  Y := Stage.start E F.work.env
  flatY := ⟨PUnit.{1},inferInstance,inferInstance,(Equiv.prodPUnit F.work.Y).symm,fun _ => rfl⟩
  Y₁ := Y
  A₁ := A₁
  U₁ := U₁
  pureY := hU
  T := (G:ℝ)^250
  s := ((G:ℝ)^190)⁻¹
  hs := shrink
  ht := by positivity
  hb := S.full.symm ▸ (by positivity : 0 ≤ (G:ℝ)^300)
  hj := S.hj
  hf := S.hf
  limit := fun j => mul_le_mul_of_nonneg_left (S.low j) (by positivity)
  small := S.small
  levels := fun i n h => ⟨(S.levels i n h).1,by
    rw [levelTop,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (S.levels i n h).2 (by positivity)⟩
  ids := S.ids
  tracks := S.track
  old := S.old
  core := S.core
  old_top := fun _ _ => (show 0 ≤ S.B.H by rw [S.full]; positivity)
  enlarged_band := fun _ _ => ⟨by change 0 ≤ S.B.H; rw [S.full]; positivity,rfl,rfl⟩
  labels := S.labels
  matched := S.match_track
  ε := S.deficit F W K a b
  δ := 0
  R₀ := (S.B.J × I) × Fin (batch G)
  Q := varGlobal K a b
  finQ := varGlobal_finite K a b
  r := S.liveTests K a b
  w := S.livePage F
  journey := .start _
  code := varAll K (S.B.J × I) a b
  φ := (varFirst K a b hm).choose
  surj := (varFirst K a b hm).choose_spec.1
  mod_eq := (varFirst K a b hm).choose_spec.2
  coded := varCoded K a b S.J ((G:ℝ)^250)
  start := by
    rw [multiLeaf_var_logSize]
    exact (sub_le_iff_le_add'.mp (le_max_right _ _))

set_option quotPrecheck false
local notation "p₀" => S.direct F W K a b hm U₁ hU
set_option maxHeartbeats 2000000 in
def directLayout {β : Type} {d : β → Band} {r : β → Parts X Z} {θ : ℝ}
    (l : S.Placement d r θ) : OldLayout hζ V U fee D A d r θ p₀ where
  time := l.time
  slot := l.slot
  key := fun i => S.key i.val
  tier := fun i => S.tier i.val
  σ := fun i => S.act i.val
  part := l.part
  height := fun _ => rfl
  sector := fun _ => rfl
  signal := fun _ => rfl
  band := fun i => congrArg (padded G) (l.band i)
  volume := S.placed l
  width := l.width
  count := l.count

theorem deficit_le {η : ℝ} (hn : 0 ≤ η)
    (h : S.J.mass * (G:ℝ)^250 * (∑ q, K.ctx.logSize (poolKit_fullExtent K (a q) (b q))) ≤
      (S.livePage F).net W (S.liveTests K a b) + η) :
    S.deficit F W K a b ≤ η := max_le hn (sub_le_iff_le_add'.mpr h)

end Sheet
end
end Erdos137.Price
#print axioms Erdos137.Price.Sheet.direct
#print axioms Erdos137.Price.Sheet.directLayout
#print axioms Erdos137.Price.Sheet.deficit_le
