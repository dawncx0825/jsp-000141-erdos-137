import UpChebMetricRowsTest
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
theorem board_shift (d₀ : Z → ℝ) (R : ℝ) (top : Option (Whole m k) → ℝ)
    (Δ : Option (Whole m k) → ℝ)
    (hd : ∀ i, d i = d₀ i + R) (hb : ∀ i j, B.top i j = d₀ i + top j) :
    (∑ i, rowsTest (boardValues_typed B ht i) (pureMatrix Y)
      (fun j => d₀ i + paceDepth I n (fun j => top j - Δ j) R j)) =
      B.diffTest Y o d hs ht + Family.taps B.bundle (fun k =>
        Δ (Sum.elim (fun _ => none) (fun p => some p.2) k)) := by
  simp only [Board.diffTest,Family.taps,Pi.zero_apply]
  erw [Fintype.sum_sum_type (fun i => (B.bundle i).taps
      (Δ (Sum.elim (fun _ => none) (fun p => some p.2) i))), Fintype.sum_prod_type,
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
    change d₀ i + (top none - Δ none) = B.top i none - Δ none
    rw [hb,add_sub_assoc]
  refine sum_congr rfl fun j _ => ?_
  let : Unique (Fin (rank n (Sum.inr (i,j) : Idx Z (Whole m k)))) := inferInstanceAs (Unique (Fin 1))
  rw [Bundle.taps,Fintype.sum_unique]
  refine congrArg₂ Test.tap (Tap.ext rfl (funext fun x => ?_) rfl) ?_
  · exact (boardValues_value B i x (pureMatrix Y (.inr (.inr j)))).trans (by
      rw [Board.right_letter]; rfl)
  change d₀ i + (top (some j) - Δ (some j)) = B.top i (some j) - Δ (some j)
  rw [hb,add_sub_assoc]
end
end Erdos137.Price
#print axioms Erdos137.Price.board_shift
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

local notation "pout" => fun j => packet hζ 1 t (U j)
local notation "Δ₀" => discountDepth (2*N) (Module.finrank ℚ E) (Trace.profile X) pout
local notation "shifted" => reduced (2*N) (Module.finrank ℚ E) (Trace.profile X) pout top

set_option maxHeartbeats 2200000 in
theorem discounted_eq :
    (rx).discounted =
      alone (boardValues_typed u.B u.ht) (pureMatrix L)
        (fun j l => u.d j + paceDepth (I₀) (2*N) shifted R l) u.seedTest := by
  change (u.p.signals.scheduledPlan hζ V U fee D A
    (u.B.diffTest L o u.c.d u.c.hs u.ht + u.c.aux)).test +
    Family.taps u.B.bundle (fun k => (Δ₀) (Sum.elim (fun _ => none) (fun p => some p.2) k)) = _
  unfold alone reduced
  erw [board_shift u.B L o u.c.d u.c.hs u.ht u.d R top Δ₀ (fun _ => rfl) u.near,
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


set_option maxHeartbeats 2200000 in
theorem income_discounted
    (p : Aligned P₀ (arrange (pureKey (I₀) (2*N) o)) e₀ e₁ false (pureMatrix L)
      u.d u.B.c (boardValues u.B) u.z) (b : ℝ) :
    u.income P₀ b (padHeight (pureHeight (N:=N) o shifted R)) =
      ((rx).disc W - b) / u.p.signals.scale := by
  have he : padHeight (pureHeight (N:=N) o shifted R) =
      transport (arrange (pureKey (I₀) (2*N) o)) (paceDepth (I₀) (2*N) shifted R) := rfl
  rw [income,joined,he,p.plain_test (boardValues_typed u.B u.ht) u.hz,paired_cost]
  unfold reserve
  rw [reserve_absorb]
  unfold Reading.disc
  rw [discounted_eq,← sub_div,add_sub_add_right_eq_sub] <;> rfl

set_option maxHeartbeats 1800000 in
theorem income_change
    (p : Aligned P₀ (arrange (pureKey (I₀) (2*N) o)) e₀ e₁ false (pureMatrix L)
      u.d u.B.c (boardValues u.B) u.z) (b : ℝ) :
    (rx).change W =
      u.income P₀ b (padHeight (pureHeight (N:=N) o shifted R)) -
      u.income P₀ b (padHeight (pureHeight (N:=N) o top R)) := by
  rw [income_discounted (a:=a) (q:=q) (i:=i) hr L u P₀ e₀ e₁ p,
      income_plain (a:=a) (q:=q) (i:=i) hr L u P₀ e₀ e₁ p,
      pureCharge,← sub_div,sub_sub_sub_cancel_right] <;> rfl

end StageRun

theorem Pace.adjusted {J : Type} {o : Option J → ℕ} {top Δ : Option J → ℝ} {R c : ℝ}
    (h : Pace o top R c) (hΔ : ∀ i, |Δ i| ≤ c) :
    Pace o (fun i => top i - Δ i) R 0 := by
  refine ⟨le_rfl,fun i => ?_,fun i => ?_,fun i j hij => ?_⟩
  · linarith only [h.nn,h.lo i,(abs_le.mp (hΔ i)).2]
  · linarith only [h.nn,h.hi i,(abs_le.mp (hΔ i)).1]
  linarith only [h.nn,h.spaced i j hij,(abs_le.mp (hΔ j)).1,(abs_le.mp (hΔ i)).2]

end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.discounted_eq
#print axioms Erdos137.Price.StageRun.income_change
#print axioms Erdos137.Price.Pace.adjusted
