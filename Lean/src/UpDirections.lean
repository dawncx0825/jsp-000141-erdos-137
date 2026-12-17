import UpMeanArch
import UpReversal
import UpLineKernel
import UpFacet

namespace Erdos137.Up
open Erdos137.Shift Erdos137.Shift.Band Erdos137.Scalar.Sink Erdos137.Price Erdos137.Relative
open NumberField Finset
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

def turn (φ : E →+* ℂ) (b : Bool) (g : Gal(E/ℚ)) :=
  if b then g else conjAt φ * g

theorem turns (φ : E →+* ℂ) (b : Bool) : Function.Involutive (turn φ b) := by
  intro g
  cases b
  · exact AlgEquiv.ext fun x => ComplexEmbedding.isConj_apply_apply (conjAt_spec φ) (g x)
  · rfl

variable {X M Z : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) {hf : (X:ℝ) < M-1}
  {a : (ZMod M)ˣ} {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  {Y : ℝ} (Q : Lines J (orbit hm hf a) Y Z)
  (w k l : ℕ)

variable (hx : 1 ≤ X) (ht : (X:ℝ) ≤ Y)

variable (side : J → Bool) (hi : Function.Injective act)
  (ho : ∀ j, (orbit hm hf a).side (side j) = hζ.autToPow ℚ (act j))
  (hw : 2*Z ≤ k*w) (hT : (Q.T l).tag = fun s => (side s.1,s.2))
  (hD : (Q.D l).tag = fun s => (side s.1,s.2))


variable (φ : E →+* ℂ) (p : Bool → J → J)
  (hp : ∀ b j, act (p b j) = turn φ b (act j))

def lineCore := ∑ b : Bool, ∑ j : J, facet b (fun s t =>
  (Q.T l).netDot (Q.D l) w k (.inl (j,s)) (.inl (p b j,t)))

include hi ho hx ht hT hD hw hp in
theorem direction (b : Bool) :
    (∑ g, whole hζ hm act Q w k l b (turn φ b g) g)/2 =
    (∑ j, facet b (fun s t =>
      (Q.T l).netDot (Q.D l) w k (.inl (j,s)) (.inl (p b j,t)))) +
    ∑ j, crossLine hζ hm act Q w k l b (act j) (turn φ b (act j)) := by
  have he := paired_sum act hi _ (turns φ b) (p b) (hp b)
    (whole hζ hm act Q w k l b)
    (fun i j => localBlock hζ hm act Q w k l b (act i) (act j))
    (fun i j => crossLine hζ hm act Q w k l b (act i) (act j))
    (absent_whole hζ hm act Q w k l hx ht side hi ho hw hT hD b)
    (fun i j => line_kernel hζ hm act Q w k l hx ht side hi ho hw hT hD b (act i) (act j))
  rw [he]
  simp only [local_eq hζ hm act Q w k l hx ht side hi ho hT hD,facet,sum_div,mul_div_assoc]
  simp only [hp]

def lineArch := ∑ i, rowArch (conjAt φ) Y
  (rowIn hζ hm act Q w k l i) (rowOut hζ hm act Q w k l i)

theorem arch_directions :
    lineArch hζ hm act Q w k l φ =
      ∑ b : Bool, (∑ g, whole hζ hm act Q w k l b (turn φ b g) g)/2 := by
  rw [lineArch,Fintype.sum_bool]
  simp only [rowArch,galArch,whole,netBlock,archK,turn,Bool.false_eq_true,ite_true,ite_false,
    col,sum_add_distrib,sum_sub_distrib,← sum_div]
  simp only [sum_comm (s:=(univ : Finset Gal(E/ℚ))) (t:=(univ : Finset (Fin (6*k+3)))),
    block,Pair.kernel]
  ring

include hi ho hx ht hT hD hw hp in
theorem line_split :
    lineArch hζ hm act Q w k l φ =
      lineCore hm Q w k l p +
      AtCut.tailCost hζ hm act Q (fun b j => turn φ b (act j)) w k l := by
  rw [arch_directions]
  simp_rw [direction hζ hm act Q w k l hx ht side hi ho hw hT hD φ p hp]
  rw [sum_add_distrib,AtCut.tailCost]
  apply congrArg ((lineCore hm Q w k l p) + ·)
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  rfl

end
end Erdos137.Up
#print axioms Erdos137.Up.line_split
