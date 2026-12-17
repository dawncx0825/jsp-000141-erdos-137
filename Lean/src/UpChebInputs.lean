import UpChebEarlier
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

theorem undo (i : I) :
    (Pi.single (.inl i) 1 : I ⊕ Coordinates n J → 𝓞 E) =
    pureMatrix M (.inl i) + ∑ b, M i b • pureMatrix M (.inr b) := by
  simp_rw [right_letter]
  funext b
  rcases b with j|j
  · simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,letter,Sum.elim_inl,
      smul_zero,sum_const_zero,add_zero]
    change _ = (1 : Matrix I I (𝓞 E)) i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h,eq_comm]
  · simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,letter,Sum.elim_inr]
    change _ = - M i j + _
    simp [Pi.single_apply]

def differences (a : ℝ) (x : W.Val (fun _ => R.X)) : Prop :=
  ∀ k i, W.HasTapMod (B.c k) (a*D k) 0 (evalAt (B.Φ k) x (pureMatrix M (.inl i)))

theorem input_zero (hs : B.spaced o D) (hc : B.captures v a)
    (hx : W.Sees ((R.neutral.scale a).read L) x) [L.WindowLaws] (ha : 0 ≤ a)
    (hd : B.differences M D a x) (k : Z) (i : I) :
    W.HasTapMod (B.c k) 0 0 (evalAt (B.Φ k) x (Pi.single (.inl i) 1)) := by
  rw [undo M i,map_add,map_sum]
  have hD : 0 ≤ D k := (add_nonneg (B.pos k none) zero_le_one).trans (hs.1 k none)
  refine ((hd k i).mono (mul_nonneg ha hD)).add (World.hasTapMod_sum ?_)
  intro b _
  rw [map_smul]
  exact ((B.coordinate M hc hx k b).mono (mul_nonneg ha (B.pos k _))).mul_left (M i b)

end Board
end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.Board.input_zero
