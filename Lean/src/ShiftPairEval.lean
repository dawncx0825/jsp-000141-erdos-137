import ShiftPairMatrix

namespace Erdos137.Shift.Pair
open Real Finset MeasureTheory
open scoped ArithmeticFunction
noncomputable section

structure Eval (a X : ℝ) (f : ℝ → ℝ) (y : ℝ) : Prop where
  int : IntervalIntegrable f volume a X
  val : (∫ u in a..X, f u) = y

namespace Eval
variable {a X : ℝ} {f g : ℝ → ℝ} {x y : ℝ}

theorem mul (h : Eval a X f x) (c : ℝ) : Eval a X (fun u => c*f u) (c*x) :=
  ⟨h.int.const_mul _,by rw [intervalIntegral.integral_const_mul,h.val]⟩

theorem sub (h : Eval a X f x) (k : Eval a X g y) :
    Eval a X (fun u => f u - g u) (x-y) :=
  ⟨h.int.sub k.int,by rw [intervalIntegral.integral_sub h.int k.int,h.val,k.val]⟩

theorem sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ι → ℝ}
    (h : ∀ i ∈ s, Eval a X (f i) (x i)) :
    Eval a X (fun u => ∑ i ∈ s, f i u) (∑ i ∈ s, x i) := by
  have hi := fun i hi => (h i hi).int
  refine ⟨⟨integrable_finsetSum s fun i h => (hi i h).1,
    integrable_finsetSum s fun i h => (hi i h).2⟩,?_⟩
  rw [intervalIntegral.integral_finsetSum hi]
  exact sum_congr rfl fun i hi => (h i hi).val

theorem down_eval {n : ℕ} (ha : 0 < a) (hx : a ≤ X) (hn : 1 ≤ n)
    (hf : Test a X f) (hg : Test a X g) :
    Eval a X (down f g n) (contact a X f g n) :=
  ⟨down_int ha hx hn hf hg,rfl⟩

theorem up_eval {n : ℕ} (ha : 0 < a) (hx : a ≤ X) (hn : 1 ≤ n)
    (hf : Test a X f) (hg : Test a X g) :
    Eval a X (up X f g n) (contact a X g f n) :=
  ⟨up_int ha hx hn hf hg,exchange ha hx hn hf.zero g⟩

end Eval
end
end Erdos137.Shift.Pair
