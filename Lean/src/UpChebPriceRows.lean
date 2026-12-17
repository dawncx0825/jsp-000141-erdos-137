import UpChebPriceBoard
import UpChebDiff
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

set_option maxHeartbeats 1400000 in
theorem board_rows (d₀ : Z → ℝ) (R : ℝ) (top : Option (Whole m k) → ℝ)
    (hd : ∀ i, d i = d₀ i + R) (hb : ∀ i j, B.top i j = d₀ i + top j) :
    (∑ i, rowsTest (boardValues_typed B ht i) (hotRows (fl v) Y)
      (fun j => d₀ i + panelDepth top R n (fl v) I j)) =
      B.diffTest Y o d hs ht + ∑ i, (B.bundle i).rotated (H fl n v i) (w fl n v i) := by
  rw [Board.diffTest,Family.taps,Fintype.sum_sum_type (fun i => (B.bundle i).rotated _ _),
    Fintype.sum_prod_type,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [rowsTest,Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · unfold Bundle.taps
    refine sum_congr rfl fun j _ => ?_
    refine congrArg₂ Test.tap (Tap.ext rfl (funext fun x => ?_) rfl) ?_
    · exact boardValues_value B i x (pureMatrix Y (.inl j))
    change d₀ i + R = d i - 0
    rw [hd,sub_zero]
  · change _ = ∑ j : Fin (n+1), _
    refine sum_congr rfl fun j _ => ?_
    refine congrArg₂ Test.tap (Tap.ext rfl (funext fun x => ?_) rfl) ?_
    · exact boardValues_flag B (fl v) i x j
    change d₀ i + weightedTop (fl v) n (top none) j =
      B.top i none + weights n (fl v) j
    rw [hb,add_assoc]
    rfl
  refine sum_congr rfl fun j _ => ?_
  let : Unique (Fin (rank n (Sum.inr (i,j) : Idx Z (Whole m k)))) := inferInstanceAs (Unique (Fin 1))
  rw [Bundle.rotated,Fintype.sum_unique]
  refine congrArg₂ Test.tap (Tap.ext rfl (funext fun x => ?_) rfl) ?_
  · have he := boardValues_value B i x (pureMatrix Y (.inr (.inr j)))
    refine he.trans ?_
    dsimp only
    rw [Board.right_letter,Fintype.sum_unique]
    simp [H,Board.bundle]
  change d₀ i + top (some j) = B.top i (some j) + 0
  rw [hb,add_zero]
end
end Erdos137.Price
#print axioms Erdos137.Price.board_rows
