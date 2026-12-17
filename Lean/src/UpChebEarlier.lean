import UpChebBoard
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
variable {R : Reading E} (B : Board I J Z E R.env n)
  {v : FinPlace E} {a : ℝ} {L : ScaledModel v R.κ}
  {W : World L.series} {x : W.Val (fun _ => R.X)}
  (M : I → Coordinates n J → 𝓞 E) (o : Option J → ℕ) (D : Z → ℝ)

def captures (v : FinPlace E) (a : ℝ) : Prop :=
  ∀ i, receives v R.κ_pos a (B.bundle i) (R.neutral.scale a)

theorem coordinate (hc : B.captures v a) (hx : W.Sees ((R.neutral.scale a).read L) x)
    [L.WindowLaws] (k : Z) (b : Coordinates n J) :
    W.HasTapMod (B.c k) (a*B.top k (part b)) 0
      (evalAt (B.Φ k) x (pureMatrix M (.inr b))) := by
  rw [right_letter]
  have hp (i : Idx Z J) := ((B.bundle i).scaled_taps hx.assigns a).mp
    (Read.le_iff.mp (hc i L) W x hx)
  rcases b with i|j
  · exact hp (.inl k) i
  · exact hp (.inr (k,j)) (⟨0,Nat.zero_lt_succ _⟩ : Fin 1)

theorem earlier (hs : B.spaced o D) (hc : B.captures v a)
    (hx : W.Sees ((R.neutral.scale a).read L) x) [L.WindowLaws] (ha : 0 ≤ a)
    (k : Z) (b : Option J) (i : Coordinates n J) (hi : o (part i) < o b) :
    W.HasTapMod (B.c k) (a*(B.top k b+1)) 0
      (evalAt (B.Φ k) x (pureMatrix M (.inr i))) :=
  (B.coordinate M hc hx k i).mono (mul_le_mul_of_nonneg_left (hs.2 k _ _ hi) ha)

end Board
end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.Board.coordinate
#print axioms Erdos137.Taps.Panel.Board.earlier
