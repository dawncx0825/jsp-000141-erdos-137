import UpChebChannel
import UpDepths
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

structure Board (I J Z : Type) [DecidableEq I] [DecidableEq J]
    (E : Type) [Field E] [NumberField E] (A : Env Y) (n : ℕ) where
  c : Z → Cut
  Φ : Z → (I ⊕ Coordinates n J → 𝓞 E) →ₗ[𝓞 E] (Y → 𝓞 E)
  typed : ∀ k b, A.Typed (c k).I (Φ k (letter I (Pi.single b 1)))
  top : Z → Option J → ℝ
  pos : ∀ k b, 0 ≤ top k b

namespace Board
variable (B : Board I J Z E A n)

def bundle : ∀ i : Idx Z J, Bundle E (Fin (rank n i)) A
  | .inl k =>
    { cut := B.c k
      y := fun a i => B.Φ k (letter I (Pi.single (.inl i) 1)) a
      typed := by
        intro x y h
        exact funext fun i => B.typed k (.inl i) h
      top := B.top k none
      pos := B.pos k none }
  | .inr (k,j) =>
    { cut := B.c k
      y := fun a _ => B.Φ k (letter I (Pi.single (.inr j) 1)) a
      typed := by
        intro x y h
        exact funext fun _ => B.typed k (.inr j) h
      top := B.top k (some j)
      pos := B.pos k (some j) }

theorem links {R : Reading E} {N : ℕ} (B : Board I J Z E R.env (2*N)) :
    wired (R:=R) N B.bundle B.Φ :=
  ⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem right_letter (M : I → Coordinates n J → 𝓞 E) (b : Coordinates n J) :
    pureMatrix M (.inr b) = letter I (Pi.single b 1) := by
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    change (1 : Matrix _ _ (𝓞 E)) b j = (Pi.single b 1 : Coordinates n J → 𝓞 E) j
    by_cases h : b = j <;> simp [Matrix.one_apply,h,eq_comm]

def spaced (o : Option J → ℕ) (D : Z → ℝ) :=
  (∀ k b, B.top k b + 1 ≤ D k) ∧
   ∀ k i j, o i < o j → B.top k j + 1 ≤ B.top k i

def make (c : Z → Cut) (Φ : Z → (I ⊕ Coordinates n J → 𝓞 E) →ₗ[𝓞 E] (Y → 𝓞 E))
    (h : ∀ k b, A.Typed (c k).I (Φ k (letter I (Pi.single b 1))))
    (d : Z → ℝ) (hd : ∀ k, 0 ≤ d k) (o : Option J → ℕ) (D : ℝ) (hD : 0 ≤ D) :
    Board I J Z E A n :=
  ⟨c,Φ,h,fun k b => d k + increment o D b,fun k b => by
    have he := ((depths o D hD).1 b 0 (by simpa)).1
    linarith [hd k]⟩

theorem make_spaced (o : Option J → ℕ) (D : ℝ) (hD : 0 ≤ D) :
    (make B.c B.Φ B.typed (fun k => B.top k none) (fun k => B.pos k none) o D hD).spaced o
      (fun k => B.top k none + diffDepth o D) := by
  have h₀ : |(0:ℝ)| ≤ D := by simpa
  constructor
  · intro k b
    simp only [make]
    linarith [((depths o D hD).1 b 0 h₀).2]
  intro k i j hij
  simp only [make]
  linarith [(depths o D hD).2 i j hij 0 0 h₀ h₀]

end Board
end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.Board.links
#print axioms Erdos137.Taps.Panel.Board.right_letter
#print axioms Erdos137.Taps.Panel.Board.make_spaced
