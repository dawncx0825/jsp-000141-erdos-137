import UpChebDiff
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
variable {R : Reading E} (B : Board I J Z E R.env n) (M : I → Coordinates n J → 𝓞 E)
  (o : Option J → ℕ) (D : Z → ℝ) (hs : B.spaced o D)
  (ht : ∀ k i, R.env.Typed (B.c k).I (B.Φ k (Pi.single (.inl i) 1)))

theorem fixed_of_split (U : Test E R.env) (hu : R.neutral = B.diffTest M o D hs ht + U)
    (v : FinPlace E) (a : ℝ) : B.fixed M D v a := by
  intro L _ W x hx k i
  rw [hu,map_add,Test.read_add,World.sees_sup] at hx
  have h := hx.1
  rw [diffTest,Family.taps,map_sum,Test.read_sum,World.sees_finset_sup] at h
  exact (((B.diff M o D hs ht k).scaled_taps h.1 a).mp (h.2 k (mem_univ _))) i

theorem captures_of_split (U : Test E R.env)
    (hu : R.neutral = U + Family.taps B.bundle 0) (v : FinPlace E) (a : ℝ) :
    B.captures v a := by
  intro i L _
  rw [hu,map_add,Test.read_add]
  apply le_sup_of_le_right
  rw [Family.taps,map_sum,Test.read_sum]
  exact Finset.le_sup (f:=fun j => (((B.bundle j).taps 0).scale a).read L) (mem_univ i)

theorem diff_free : (B.diffTest M o D hs ht).fee = 0 := by
  simp [diffTest,Family.taps,Bundle.taps,Test.tap,Cmd.fee]

end Board
end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.Board.fixed_of_split
#print axioms Erdos137.Taps.Panel.Board.captures_of_split
#print axioms Erdos137.Taps.Panel.Board.diff_free
