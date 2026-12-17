import UpTapUnmark
import UpTapScope
import PricePaidRoad
namespace Erdos137.Taps
open Erdos137.Scalar Erdos137.Relative Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Clear
open NumberField Finset
open scoped Classical
noncomputable section
variable {E F I J : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E] [DecidableEq I] [DecidableEq J]
  {n : ℕ} (M : I → Coordinates n J → 𝓞 E) (o : Option J → ℕ) (q : I → ℕ)
  (g : Gal(E/F)) (z : Fin 2 → 𝓞 E)

def admissibleRow (h : ℕ) (b : Option J) (Y : Coordinates n J → 𝓞 E) : Prop :=
  liftRows (algebraMap (𝓞 E) E) Y ∈ scope M (o ∘ part) q h (o b)

def receivesRows (a : Fin (n+1) → ℕ) (u : J → ℕ) : Prop :=
  (∀ i, 0 < a i → admissibleRow M o q (a i) none (mainForm J (rho n (integralMark g z) i))) ∧
  ∀ j, 0 < u j → admissibleRow M o q (u j) (some j) (Pi.single (.inr j) 1)

variable {B : Type} [Fintype B] [DecidableEq B] {m : B → ℕ} {k : ℕ}

theorem paid_receives
    (R : Whole m k → Coordinates n (Whole m k) → E)
    (D : Whole m k → ℕ) (A : Coordinates n (Whole m k) → Coordinates n (Whole m k) → 𝓞 E)
    (hi : ∀ i j, IsIntegral ℤ ((D i:E)*R i j)) (hz : ∀ i, D i ≠ 0)
    (O : Option (Whole m k) → ℕ) (Q : Whole m k → ℕ) (a : Fin (n+1) → ℕ) (u : Whole m k → ℕ)
    (x : Coordinates n (Whole m k) → Whole m k → E)
    (W : Coordinates n (Whole m k) → Coordinates n (Whole m k) → E)
    (he : ∀ j b, (rowDen g z j:E) * (∑ i, x j i * R i b) =
       (paidRow g z (Sum.elim a u) j b:E) + (rowDen g z j:E) * W j b)
    (hw : ∀ j b, W j b ≠ 0 → O (part b) < O (part j))
    (hx : ∀ j, 0 < Sum.elim a u j → ∀ i, Q i < Sum.elim a u j → x j i = 0) :
    receivesRows (graphRows R D A hi) O (graphOrder Q) g z a u := by
  have H (j) (hj : 0 < Sum.elim a u j) :
      admissibleRow (graphRows R D A hi) O (graphOrder Q) (Sum.elim a u j)
        (part j) (paidRow g z (Sum.elim a u) j) :=
    transfer (fun b => O (part b) < O (part j)) R D A hi Q hz (x j)
      (hx j hj) (W j) (hw j) (rowDen g z j)
      (liftRows (algebraMap (𝓞 E) E) (paidRow g z (Sum.elim a u) j)) (he j)
  constructor
  · intro i hi
    have h := H (.inl i) hi
    have heq : paidRow g z (Sum.elim a u) (.inl i) = mainForm (Whole m k) (rho n (integralMark g z) i) := by
      unfold paidRow
      exact ite_eq_right (show Sum.elim a u (.inl i) ≠ 0 from hi.ne')
    rw [heq] at h
    exact h
  · intro i hi
    have h := H (.inr i) hi
    have heq : paidRow g z (Sum.elim a u) (.inr i) = Pi.single (.inr i) 1 := by
      unfold paidRow
      rw [ite_eq_right (show Sum.elim a u (.inr i) ≠ 0 from hi.ne')]
      funext b
      simp [Pi.single_apply]
    rw [heq] at h
    exact h

end
end Erdos137.Taps
#print axioms Erdos137.Taps.paid_receives
