import PriceSynchronized
import UpChebBoard
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Taps Erdos137.Taps.Panel
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E]
  {X Z : Type} [Finite X] [Nonempty X] [Fintype Z] {A : Env X}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n : ℕ}
  (B : Board I J Z E A n)
  (ht : ∀ k i, A.Typed (B.c k).I (B.Φ k (Pi.single (.inl i) 1)))

def boardValues (k : Z) (x : X) (i : I ⊕ Coordinates n J) :=
  B.Φ k (Pi.single i 1) x

omit [Finite X] [Nonempty X] [Fintype Z] [Fintype I] [Fintype J] in
theorem boardValues_right (k : Z) (x : X) (j : Coordinates n J) :
    boardValues B k x (.inr j) = B.Φ k (letter I (Pi.single j 1)) x := by
  have he : (Pi.single (Sum.inr j) 1 : I ⊕ Coordinates n J → 𝓞 E) =
      letter I (Pi.single j 1) := by
    funext i
    cases i <;> simp [Pi.single_apply,letter]
  rw [boardValues,he]

omit [Finite X] [Nonempty X] [Fintype Z] [Fintype I] [Fintype J] in
include ht in
theorem boardValues_typed (k : Z) : A.Typed (B.c k).I (boardValues B k) := by
  intro x y e
  funext i
  rcases i with i|i
  · exact ht k i e
  rw [boardValues_right,boardValues_right]
  exact B.typed k i e

omit [Finite X] [Nonempty X] [Fintype Z] in
theorem boardValues_value (k : Z) (x : X) (a : I ⊕ Coordinates n J → 𝓞 E) :
    (∑ j, a j * boardValues B k x j) = B.Φ k a x := by
  have he : (∑ i, a i • (Pi.single i 1 : I ⊕ Coordinates n J → 𝓞 E)) = a := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  have h := congrArg (fun b => B.Φ k b x) he
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,boardValues] using h

variable {F : Type} [Field F] [NumberField F] [Algebra F E]
  {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
  (B₀ : Board I (Whole m k) Z E A n) (f : Erdos364.Relative.Flag F)

omit [Finite X] [Nonempty X] [Fintype Z] in
theorem boardValues_flag (a : Z) (x : X) (i : Fin (n+1)) :
    (∑ j, flagGrid E I m k n f i j * boardValues B₀ a x j) =
      ∑ j, primary E n f i j * B₀.Φ a (letter I (Pi.single (.inl j) 1)) x := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [flagGrid,rightPad,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,
    zero_add,add_zero,boardValues_right]
  rfl

end
end Erdos137.Price
#print axioms Erdos137.Price.boardValues_typed
#print axioms Erdos137.Price.boardValues_flag
