import UpChebStaging
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {E I J Z Y : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype Z]
  [Finite Y] [Nonempty Y] {A : Env Y} {n : ℕ}


attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
namespace Board
variable (B : Board I J Z E A n) (M : I → Coordinates n J → 𝓞 E)
  (o : Option J → ℕ) (D : Z → ℝ) (hs : B.spaced o D)
  (ht : ∀ k i, A.Typed (B.c k).I (B.Φ k (Pi.single (.inl i) 1)))

include ht in
theorem diff_typed (k : Z) (i : I) :
    A.Typed (B.c k).I (B.Φ k (pureMatrix M (.inl i))) := by
  intro x y hxy
  have hh := ht k i hxy
  rw [undo M i,map_add,map_sum,Pi.add_apply,Pi.add_apply] at hh
  have he : (∑ b, B.Φ k (M i b • pureMatrix M (.inr b))) x =
      (∑ b, B.Φ k (M i b • pureMatrix M (.inr b))) y := by
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,right_letter]
    exact sum_congr rfl fun b _ => congrArg (fun a => M i b • a) (B.typed k b hxy)
  exact add_right_cancel (hh.trans (by rw [he]))

def diff (k : Z) : Bundle E I A where
  cut := B.c k
  y x i := B.Φ k (pureMatrix M (.inl i)) x
  typed := by
    intro x y h
    exact funext fun i => B.diff_typed M ht k i h
  top := D k
  pos := (add_nonneg (B.pos k none) zero_le_one).trans (hs.1 k none)

def diffTest := Family.taps (B.diff M o D hs ht) 0

theorem diff_pure : (B.diffTest M o D hs ht).Pure :=
  Family.pure _

end Board
end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.Board.diff_typed
#print axioms Erdos137.Taps.Panel.Board.diff_pure
