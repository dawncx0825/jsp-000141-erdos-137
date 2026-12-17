import PriceObserve
import UpOutside

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Relative Erdos137.Up Erdos137.Shift Pair
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {T : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E)

def chargeAt (T : ℝ) (V : Actual E) (v : FinPlace E) (D : ℕ) (t : ℝ) :=
  Scalar.contact (kernel hζ v (D:=D))
    (fun x => (cutVal T x.2 ((v.resPrime.val:ℝ)^x.1.val/t) V : ℝ))

def excess (T : ℝ) (v : FinPlace E) (D : ℕ) (t : ℝ) :=
  ∑ i, (chargeAt hζ T (U i) v D t - chargeAt hζ T (V i) v D t)

def excessAt (T : ℝ) (v : FinPlace E) :=
  ∑ i, (atPlace hζ 1 T (U i) v.mathlib - atPlace hζ 1 T (V i) v.mathlib)

theorem excess_integral (ht : 1 ≤ T)
    (hv : ∀ i g u, 0 < u → u < 1 → (V i g).eval u = 0)
    (hu : ∀ i g u, 0 < u → u < 1 → (U i g).eval u = 0)
    (hc : ∀ i σ u, 0 < u →
      (cutVal T σ u (V i):ℝ) = observe T (V i) σ u ∧
      (cutVal T σ u (U i):ℝ) = observe T (U i) σ u)
    (v : FinPlace E) {D : ℕ} (hd : Nat.log v.resPrime.val ⌊T⌋₊ ≤ D) :
    Eval (1/(v.resPrime.val:ℝ)) 1
      (excess hζ V U T v D) (excessAt hζ V U T v) :=
  Eval.sum univ fun i _ =>
    (cut_price hζ v (U i) ht (hu i) hd (fun σ u h => (hc i σ u h).2)).sub
      (cut_price hζ v (V i) ht (hv i) hd (fun σ u h => (hc i σ u h).1))

theorem excess_sum (s : Finset (FinPlace E)) (hs : costSet E M 1 T ⊆ s) :
    (∑ v ∈ s, v.place.weight * excessAt hζ V U T v) =
      (∑ i, (packet hζ 1 T (U i)).C) - ∑ i, (packet hζ 1 T (V i)).C := by
  simp only [excessAt,mul_sum,mul_sub]
  rw [sum_comm]
  simp only [sum_sub_distrib,packet_sum hζ _ _ _ s hs]

end
end Erdos137.Price

namespace Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative Erdos137.Shift.Band Erdos137.Price
open NumberField Finset Module Erdos137.Scalar.Sink.Cyclotomic
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  (w k : ℕ) (T : ℝ) (hT : (X:ℝ) ≤ T)

include d hT in
theorem roster_excess (hx : 1 ≤ (X:ℝ)) (v : FinPlace E)
    {D : ℕ} (hl : Nat.log v.resPrime.val ⌊T⌋₊ ≤ D) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := entry hζ hm hf C (fun i => i.val) act Q r n w k T
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k T
    Shift.Pair.Eval (1/(v.resPrime.val:ℝ)) 1
      (excess hζ V U T v D) (excessAt hζ V U T v) := by
  intro C act n V U
  refine excess_integral hζ V U (hx.trans hT) ?_ ?_ ?_ v hl
  · intro i
    unfold V entry startRow
    exact galRow_zero hζ hm _ _ _ _
  · intro i
    unfold U exitRow endRow
    exact galRow_zero hζ hm _ _ _ _
  exact fun i σ u hu => counted d w k T hT σ hu i

end
end Erdos137.Up
#print axioms Erdos137.Up.roster_excess
#print axioms Erdos137.Price.excess_sum
