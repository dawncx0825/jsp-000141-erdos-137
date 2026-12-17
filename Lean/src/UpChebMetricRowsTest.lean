import UpChebMetricColumns
import PricePriorEdges
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Taps Erdos137.Taps.Panel
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [Field F] [NumberField F] [Algebra F E]
  {X Z : Type} [Finite X] [Nonempty X] [Fintype Z] {A : Env X}
  {I α : Type} [Fintype I] [DecidableEq I] [Fintype α] {n : ℕ}
  {m : α → ℕ} {k : ℕ} (B : Board I (Whole m k) Z E A n)
  (Y : I → Coordinates n (Whole m k) → 𝓞 E)
  (o : Option (Whole m k) → ℕ) (d : Z → ℝ) (hs : B.spaced o d)
  (ht : ∀ k i, A.Typed (B.c k).I (B.Φ k (Pi.single (.inl i) 1)))
  (fl : FinPlace E → Erdos364.Relative.Flag F) (v : FinPlace E)
open D5
set_option maxHeartbeats 1400000 in
theorem board_plain (d₀ : Z → ℝ) (R : ℝ) (top : Option (Whole m k) → ℝ)
    (hd : ∀ i, d i = d₀ i + R) (hb : ∀ i j, B.top i j = d₀ i + top j) :
    (∑ i, rowsTest (boardValues_typed B ht i) (pureMatrix Y)
      (fun j => d₀ i + paceDepth I n top R j)) =
      B.diffTest Y o d hs ht + Family.taps B.bundle 0 := by
  simp only [Board.diffTest,Family.taps,Pi.zero_apply]
  erw [Fintype.sum_sum_type (fun i => (B.bundle i).taps 0), Fintype.sum_prod_type,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold rowsTest
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · unfold Bundle.taps
    refine sum_congr rfl fun j _ => ?_
    refine congrArg₂ Test.tap (Tap.ext rfl (funext fun x => ?_) rfl) ?_
    · exact boardValues_value B i x (pureMatrix Y (.inl j))
    change d₀ i + R = d i - 0
    rw [hd,sub_zero]
  · unfold Bundle.taps
    refine sum_congr rfl fun j _ => ?_
    refine congrArg₂ Test.tap (Tap.ext rfl (funext fun x => ?_) rfl) ?_
    · exact (boardValues_value B i x (pureMatrix Y (.inr (.inl j)))).trans (by
        rw [Board.right_letter]; rfl)
    change d₀ i + top none = B.top i none - 0
    rw [hb,sub_zero]
  refine sum_congr rfl fun j _ => ?_
  let : Unique (Fin (rank n (Sum.inr (i,j) : Idx Z (Whole m k)))) := inferInstanceAs (Unique (Fin 1))
  rw [Bundle.taps,Fintype.sum_unique]
  refine congrArg₂ Test.tap (Tap.ext rfl (funext fun x => ?_) rfl) ?_
  · exact (boardValues_value B i x (pureMatrix Y (.inr (.inr j)))).trans (by
      rw [Board.right_letter]; rfl)
  change d₀ i + top (some j) = B.top i (some j) - 0
  rw [hb,sub_zero]
end
end Erdos137.Price
#print axioms Erdos137.Price.board_plain
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  {K : Type} [Field K] [NumberField K] [Algebra K E] {r : 𝓞 F} (hr : r^2=3)
  {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  {X Y N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
  (D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j))
  (A : Arrangement hζ V U fee D)
  (v : FinPlace E) {P : Jets.Prism v.resPrime E}
  (L : GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) → Coordinates (2*N) (Whole m k) → 𝓞 E)
  (o : Option (Whole m k) → ℕ)
local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2*N) (Whole m k)


open Filter Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
variable {G s : ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}
variable {hζ V U fee D A o}


namespace StageRun
open D5 Erdos137.Calibration Erdos137.Scalar.Frame.Polar
variable (u : StageRun W A o Z G N s top R)
local notation "rx" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L u.c
def seedTest := (u.p.signals.scheduledPlan hζ V U fee D A u.c.aux).test
def joined := pairedTest u.seedTest u.reserve

set_option maxHeartbeats 2000000 in
theorem neutral_eq :
    (rx).neutral =
      alone (boardValues_typed u.B u.ht) (pureMatrix L)
        (fun j l => u.d j + paceDepth (I₀) (2*N) top R l) u.seedTest := by
  change (u.p.signals.scheduledPlan hζ V U fee D A
    (u.B.diffTest L o u.c.d u.c.hs u.ht + u.c.aux)).test + Family.taps u.B.bundle 0 = _
  unfold alone
  erw [board_plain u.B L o u.c.d u.c.hs u.ht u.d R top (fun _ => rfl) u.near,
    seedTest,test_edges,test_edges]
  ac_rfl

local notation "m₀" => Fintype.card (Γ)
variable {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
  (P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃
      ((Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) +
       (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))) Z)
  (e₀ e₁ : Fin (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) ≃
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))
set_option quotPrecheck false

def income (b : ℝ) (h : Fin (m₀+m₀) → ℝ) :=
  W.C.cost (P₀.xTest u.joined h) / u.p.signals.scale -
    (b + W.C.cost u.reserve) / u.p.signals.scale

theorem income_base (h : Fin (m₀+m₀) → ℝ) :
    u.income P₀ (W.C.cost u.seedTest) h =
      (W.C.cost (P₀.xTest u.joined h) - W.C.cost u.joined) / u.p.signals.scale := by
  rw [income,sub_div,joined,paired_cost]

theorem income_concave (g J : Fin (m₀+m₀) → ℝ) (b : ℝ) :
    ConcaveOn ℝ (orderedBox (m₀+m₀) R)
      (fun h => mainBill h g J - u.income P₀ b h) :=
  P₀.x_concave u.joined W g J u.p.signals.scale_pos
    ((b + W.C.cost u.reserve) / u.p.signals.scale) R

set_option maxHeartbeats 2200000 in
theorem income_mixed (f : Flag F)
    (p : Aligned P₀ (arrange (hotKey o (I₀) (2*N))) e₀ e₁ true (Matrix.of (hotRows f L))
      u.d u.B.c (boardValues u.B) u.z) (b : ℝ) :
    u.income P₀ b (padHeight (hotHeight (N:=N) f o top R)) = u.mixedCharge L f b := by
  have he : padHeight (hotHeight (N:=N) f o top R) =
      transport (arrange (hotKey o (I₀) (2*N))) (panelDepth top R (2*N) f (I₀)) := rfl
  rw [income,joined,he,p.hot_test (boardValues_typed u.B u.ht) u.hz]
  unfold reserve
  rw [mix_absorb]
  rw [← sub_div,← sub_sub] <;> rfl

set_option maxHeartbeats 2200000 in
theorem income_plain
    (p : Aligned P₀ (arrange (pureKey (I₀) (2*N) o)) e₀ e₁ false (pureMatrix L)
      u.d u.B.c (boardValues u.B) u.z) (b : ℝ) :
    u.income P₀ b (padHeight (pureHeight (N:=N) o top R)) =
      u.pureCharge (a:=a) (q:=q) (i:=i) hr L b := by
  have he : padHeight (pureHeight (N:=N) o top R) =
      transport (arrange (pureKey (I₀) (2*N) o)) (paceDepth (I₀) (2*N) top R) := rfl
  rw [income,joined,he,p.plain_test (boardValues_typed u.B u.ht) u.hz,paired_cost]
  unfold reserve
  rw [reserve_absorb]
  unfold pureCharge Reading.cold
  rw [neutral_eq,← sub_div,add_sub_add_right_eq_sub] <;> rfl

end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.neutral_eq
#print axioms Erdos137.Price.StageRun.income_base
#print axioms Erdos137.Price.StageRun.income_mixed
#print axioms Erdos137.Price.StageRun.income_plain
#print axioms Erdos137.Price.StageRun.income_concave
