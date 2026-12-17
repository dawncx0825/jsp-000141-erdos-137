import ShiftPairCut
import ShiftPairEval

namespace Erdos137.Shift.Pair
open Real Finset MeasureTheory
open scoped ArithmeticFunction
noncomputable section
variable {M i j : ℕ} {a X : ℝ} {f w : ℕ → ℝ → ℝ}

def diagRow (a X : ℝ) (M : ℕ) (w f : ℕ → ℝ → ℝ) (j : ℕ) :=
  ∑ i ∈ tags M, diagonal M i j * contact a X (w j) (f i) 1

def downRow (a X : ℝ) (M : ℕ) (w f : ℕ → ℝ → ℝ) (j : ℕ) :=
  ∑ n ∈ nset a X, ∑ i ∈ tags M, Λ n * link M n i j * contact a X (w j) (f i) n

def upRow (a X : ℝ) (M : ℕ) (w f : ℕ → ℝ → ℝ) (i : ℕ) :=
  ∑ n ∈ nset a X, ∑ j ∈ tags M, Λ n * link M n i j * contact a X (f j) (w i) n

theorem eval_same (ha : 0 < a) (hx : a ≤ X) (hw : Test a X (w j))
    (hf : ∀ i ∈ tags M, Test a X (f i)) :
    Eval a X (fun u => w j u * same M f j u / u^2) (diagRow a X M w f j) := by
  have he : (fun u => w j u * same M f j u / u^2) =
      fun u => ∑ i ∈ tags M, diagonal M i j * down (w j) (f i) 1 u := by
    funext u
    rw [same,mul_sum,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [down,Nat.cast_one,div_one]
    ring
  rw [he]
  exact Eval.sum _ (fun i hi => (Eval.down_eval ha hx le_rfl hw (hf i hi)).mul _)

theorem eval_low (ha : 0 < a) (hx : a ≤ X) (hw : Test a X (w j))
    (hf : ∀ i ∈ tags M, Test a X (f i)) :
    Eval a X (fun u => w j u * lowSum a X M f j u / u^2) (downRow a X M w f j) := by
  have he : (fun u => w j u * lowSum a X M f j u / u^2) =
      fun u => ∑ n ∈ nset a X, ∑ i ∈ tags M, Λ n * link M n i j * down (w j) (f i) n u := by
    funext u
    rw [lowSum,mul_sum,sum_div]
    refine sum_congr rfl fun n _ => ?_
    rw [low,mul_sum,mul_sum,sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold down
    ring
  rw [he]
  exact Eval.sum _ (fun n hn => Eval.sum _ (fun i hi =>
    (Eval.down_eval ha hx (mem_Ioc.mp hn).1 hw (hf i hi)).mul _))

theorem eval_high (ha : 0 < a) (hx : a ≤ X) (hw : Test a X (w i))
    (hf : ∀ j ∈ tags M, Test a X (f j)) :
    Eval a X (fun u => w i u * highSum a X M f i u / u^2) (upRow a X M w f i) := by
  have he : (fun u => w i u * highSum a X M f i u / u^2) =
      fun u => ∑ n ∈ nset a X, ∑ j ∈ tags M, Λ n * link M n i j * up X (w i) (f j) n u := by
    funext u
    rw [highSum,mul_sum,sum_div]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n*u ≤ X
    · rw [ite_eq_left h,high,mul_sum,mul_sum,sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [up,ite_eq_left h]
      ring
    · simp [h,up]
  rw [he]
  exact Eval.sum _ (fun n hn => Eval.sum _ (fun j hj =>
    (Eval.up_eval ha hx (mem_Ioc.mp hn).1 hw (hf j hj)).mul _))

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.eval_high
