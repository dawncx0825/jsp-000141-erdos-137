import PriceRealized
import PriceSigned
import PriceReady

namespace Erdos137.Relative
open NumberField Module Real Finset Erdos364.Relative Erdos137.Price Erdos137.Shift
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets MeasureTheory
open scoped Classical
noncomputable section
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : FinPlace E} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} (S : Selected v D z f)

theorem Selected.rate_int (n : ℕ) :
    IntervalIntegrable (fun t => S.rate n t (f.w/t)) MeasureTheory.volume (1/(v.resPrime.val:ℝ)) 1 := by
  unfold rate
  have hi (m : ℕ) : IntervalIntegrable (fun t => bandCharge S n m t (f.w/t))
      MeasureTheory.volume (1/(v.resPrime.val:ℝ)) 1 := by
    simp_rw [S.charge_eq]
    have hp : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.prop.pos
    exact ((((S.headRate_int n m).comp_div (pow_pos hp m).ne').const_mul _).sub
      (((older_int m).const_mul _).div_const _)).intervalIntegrable
  exact ⟨integrable_finsetSum _ fun i _ => (hi i).1,
    integrable_finsetSum _ fun i _ => (hi i).2⟩

variable [IsGalois ℚ E] [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K]
  {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  {I : Type} [Fintype I] (V U : I → Actual E)

def Selected.realRate (Y T : ℝ) (n L : ℕ) (t : ℝ) :=
  S.rate n t (f.w/t) + ((n:ℝ)+1)*meanContact v Y n t D.Q L + excess hζ V U T v L t

include hm hg hu in
theorem Selected.realRate_eval {Y T : ℝ} (n L : ℕ) (hy : 1 ≤ Y)
    (hL : Nat.log v.resPrime.val ⌊Y⌋₊ ≤ L)
    (he : Pair.Eval (1/(v.resPrime.val:ℝ)) 1
      (excess hζ V U T v L) (excessAt hζ V U T v)) :
    Pair.Eval (1/(v.resPrime.val:ℝ)) 1 (S.realRate hζ V U Y T n L)
      ((∫ t in (1/(v.resPrime.val:ℝ))..1, S.rate n t (f.w/t)) +
        ((n:ℝ)+1)*atPlace hζ 1 Y (traceRow n) v.mathlib + excessAt hζ V U T v) := by
  have h := (mean_eval v Y n hζ hm hg hu D.Q hy hL).mul ((n:ℝ)+1)
  unfold realRate
  refine ⟨((S.rate_int n).add h.int).add he.int,?_⟩
  rw [intervalIntegral.integral_add ((S.rate_int n).add h.int) he.int,
    intervalIntegral.integral_add (S.rate_int n) h.int,h.val,he.val]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.Selected.realRate_eval
