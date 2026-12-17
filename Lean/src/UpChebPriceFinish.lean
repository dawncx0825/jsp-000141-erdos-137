import UpChebPricePhysical
import PriceOpening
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
structure Sheet (A : Arrangement hζ V U fee D) (G : ℕ) where
  B : Signals I E X Z G
  e : ℝ
  H : B.J × I → ℝ
  f : Parts X Z → Sector
  J : Sector
  hf : fixed B f
  hj : J.mass = B.ω₀
  full : B.H = (G:ℝ)^300
  low : ∀ i, (G:ℝ)^250 ≤ H i
  small : e < 1
  levels : ∀ i : Parts X Z, ∀ n : ℕ, portion i = 1/(2:ℝ)^n →
    (Calendar.pad G).z ≤ (1-e)^n ∧ levelTop ((G:ℝ)^250) n ≤ B.H
  ι : Type
  [enum : Fintype ι]
  F : Factory E ι (B.J × I) (batch G) e H portion (fun l _ => f l) 0 univ J
  ids : Type
  [finId : Fintype ids]
  key : ids → MarkIndex B.J I X Z
  tier : ids → Fin (batch G)
  act : ids → Gal(E/ℚ)
  core : ids → Band
  old : Finset ids
  labels : ↥(oldᶜ) ≃ Nominal B hζ V U fee D A
  new : ∀ i : ↥(oldᶜ), key i = (labels i).1 ∧ tier i = (labels i).2.1 ∧
    act i = (labels i).2.2.1 ∧ core i = nominalBand B hζ V U fee D A (labels i).1 (labels i).2.2

attribute [instance] Sheet.enum Sheet.finId

namespace Sheet
variable (S : Sheet A G)
abbrev Axis := MarkIndex S.B.J I X Z × Fin (batch G)
def tags (a : S.Axis) := (S.B.C a.1).I a.2
def x (a : S.Axis) := (S.B.C a.1).signal a.2
theorem typed (a : S.Axis) : S.B.env.Typed (S.tags a) (S.x a) :=
  (S.B.C a.1).typed a.2
def pos (q : S.B.J × I) (l : Parts X Z) (i : Fin (batch G)) : S.Axis := ((q.1,q.2,l),i)
theorem tags_eq (q : S.B.J × I) (l : Parts X Z) (i : Fin (batch G)) :
    S.tags (S.pos q l i) = S.f l := S.hf q.1 q.2 l i

def fleet : Group S.B S.e S.H S.f S.J := S.F.run (source_typed S.B S.hf)
def track (i : S.ids) : Track E S.B.env where
  sector := (S.B.C (S.key i)).I (S.tier i)
  x := fun y => S.act i • (S.B.C (S.key i)).signal (S.tier i) y
  typed := ((S.B.C (S.key i)).typed (S.tier i)).post _
  band := padded G (S.core i)
  height := S.B.H
  mult := 1
  ne := one_ne_zero

theorem match_track (i : ↥(S.oldᶜ)) :
    Matches S.B hζ V U fee D A (trim (S.track i) (S.core i)) (S.labels i) := by
  obtain ⟨hk,ht,ha,hc⟩ := S.new i
  refine ⟨rfl,?_,?_,hc⟩
  · exact congrArg₂ (fun j k => (S.B.C j).I k) hk ht
  · exact congrArg₂ (fun (a : Gal(E/ℚ)) (f : _ → 𝓞 E) => fun y => a • f y) ha
      (congrArg₂ (fun j k => (S.B.C j).signal k) hk ht)

def last := Alphabet.now S.tags S.x S.typed (fun i => (S.key i,S.tier i))
  S.act (fun i => padded G (S.core i)) (fun _ => S.B.H) S.pos S.F S.tags_eq

theorem last_page :
    S.last = page S.fleet (Track.archive S.track) (archivedCost S.track univ) := rfl

variable {W : WindowPrice.System E} {N : ℕ}

structure Seed (W : WindowPrice.System E) (N : ℕ) where
  queries : Type
  [finR : Fintype queries]
  Q : Type
  [addQ : AddCommGroup Q]
  [finQ : Finite Q]
  r : queries → Query E (S.B.J × I → Vec E (batch G)) S.J
  root : Page E (S.B.J × I) (batch G) S.J
  ε : ℝ
  price : ℝ
  route : Route W r root S.last price
  code : (S.B.J × I → Vec E (batch G)) → Q
  φ : Q →+ ((S.B.J × I) × Fin (batch G) → ModO E N)
  surj : Function.Surjective φ
  mod_eq : ∀ z i, φ (code z) i = modO N (Prior.flat z i)
  coded : Coded code r ((G:ℝ)^250)
  start : S.J.mass*(G:ℝ)^250*log (Nat.card Q) ≤ root.net W r + ε

attribute [instance] Seed.finR Seed.addQ Seed.finQ
variable (g : S.Seed W N)
  (Y : Stage E S.fleet.work.env) (hY : Y.Flat)
  {Z₁ : Type} [Finite Z₁] [Nonempty Z₁] (A₁ : Env Z₁)
  (U₁ : Test E A₁) (hU₁ : U₁.Pure)

theorem shrink : ((G:ℝ)^190)⁻¹ ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hg : G = 0
  · simp [hg]
  have h : (1:ℝ) ≤ G := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg
  exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ h)⟩

set_option maxHeartbeats 2000000 in
def assemble : Assembly W A G N where
  B := S.B
  e := S.e
  H := S.H
  f := S.f
  J := S.J
  F := S.fleet
  Y := Y
  flatY := hY
  Y₁ := Z₁
  A₁ := A₁
  U₁ := U₁
  pureY := hU₁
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
  ε := g.ε + (g.price - g.route.choose)
  δ := g.route.choose
  R₀ := g.queries
  Q := g.Q
  r := g.r
  w := g.root
  journey := g.route.choose_spec.1
  code := g.code
  φ := g.φ
  surj := g.surj
  mod_eq := g.mod_eq
  coded := g.coded
  start := g.start.trans (add_le_add le_rfl
    (le_add_of_nonneg_right (sub_nonneg.mpr g.route.choose_spec.2)))

local notation "p" => S.assemble g Y hY A₁ U₁ hU₁
theorem cost_eq : (p).ε + (p).δ = g.ε + g.price :=
  show g.ε + (g.price - g.route.choose) + g.route.choose = _ by ring

structure Placement {β : Type} (d : β → Band) (r : β → Parts X Z) (θ : ℝ) where
  time : S.B.κ = exp (-θ)
  slot : ↥S.old → β
  part : ∀ i : ↥S.old, r (slot i) = (S.key i).2.2
  band : ∀ i : ↥S.old, S.core i = d (slot i)
  volume : ∀ j k,
    (∑ i ∈ (univ.filter (fun i : ↥S.old => S.key i.val = j)) with S.tier i.val = k, (S.core i).len) =
      S.B.old j.1 j.2.2
  width : ∀ j : MarkIndex S.B.J I X Z, |S.B.old j.1 j.2.2| ≤ (G:ℝ)^80/2
  count : ∀ j k, 4*(((univ.filter (fun i : ↥S.old => S.key i.val = j)).filter
      (fun i : ↥S.old => S.tier i.val = k)).card:ℝ) ≤ (G:ℝ)^80

theorem placed {β : Type} {d : β → Band} {r : β → Parts X Z} {θ : ℝ}
    (l : S.Placement d r θ) (j : MarkIndex S.B.J I X Z) (k : Fin (batch G)) :
    (∑ i ∈ (univ.filter (fun i : ↥S.old => S.key i.val = j)) with S.tier i.val = k,
      (d (l.slot i)).len) = S.B.old j.1 j.2.2 := by
  simp only [← l.band]
  exact l.volume j k

set_option maxHeartbeats 2000000 in
def layout {β : Type} {d : β → Band} {r : β → Parts X Z} {θ : ℝ}
    (l : S.Placement d r θ) : OldLayout hζ V U fee D A d r θ p where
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

end Sheet
end
end Erdos137.Price
#print axioms Erdos137.Price.Sheet.assemble
#print axioms Erdos137.Price.Sheet.layout
