import ShiftSlots
import ShiftLowSlot

namespace Erdos137.Shift
open Real Finset MeasureTheory
open scoped ArithmeticFunction
noncomputable section

private lemma moving {f : ℕ → ℝ → ℝ} {T : ℝ → ℕ}
    (hT : Measurable T) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun u => ∑ n ∈ Ioc 0 (T u), f n u) := by
  apply Measurable.comp (g := fun p : ℕ × ℝ => ∑ n ∈ Ioc 0 p.1, f n p.2)
    (f := fun u => (T u,u)) _ (hT.prodMk measurable_id)
  apply measurable_from_prod_countable_right
  intro k
  change Measurable (fun y => ∑ n ∈ Ioc 0 k, f n y)
  exact Finset.measurable_sum _ (fun n _ => hf n)

lemma carry_measurable (θ A B : ℝ) : Measurable (fun t => (carry θ A B t:ℝ)) := by
  unfold carry
  fun_prop

lemma carryAvg_measurable (M : ℕ) (A B : ℝ) : Measurable (carryAvg M A B) := by
  unfold carryAvg
  exact (Finset.measurable_sum _ (fun i _ => carry_measurable (label M i) A B)).div_const _

lemma lowCount_measurable (M j n : ℕ) : Measurable (fun v => lowCount M j v n) := by
  unfold lowCount
  apply Finset.measurable_sum
  intro i _
  by_cases hi : (n*i)%M = j
  · simp only [hi,ite_true,rowCount]
    fun_prop
  · simp [hi,measurable_const]

lemma lower_measurable (M j : ℕ) (A B : ℝ) : Measurable (fun u : ℝ =>
    lower M j (ramDepth M (M*(A*u))) (B*u)) := by
  have h : Measurable (fun n : ℕ => Nat.log M n) := measurable_of_countable _
  have h1 := moving (f:= fun n v => Λ n * lowCount M j v n)
    (T:=fun v => ⌊M*v⌋₊) (by fun_prop) (fun n => (lowCount_measurable M j n).const_mul _)
  have h2 : Measurable (fun u : ℝ => ramDepth M (M*(A*u))) :=
    h.comp (show Measurable (fun u : ℝ => ⌊M*(A*u)⌋₊) by fun_prop)
  refine (h1.comp (show Measurable (fun u : ℝ => B*u) by fun_prop)).add ?_
  apply Measurable.comp (g := fun p : ℕ × ℝ => lowRam M p.1 p.2)
    (f := fun u : ℝ => (ramDepth M (M*(A*u)),B*u)) _ (h2.prodMk (by fun_prop))
  apply measurable_from_prod_countable_right
  intro k
  change Measurable (lowRam M k)
  unfold lowRam
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro n _
  unfold baseFloor
  fun_prop

lemma ordinaryLow_measurable : Measurable ordinaryLow := by
  unfold ordinaryLow
  exact moving (by fun_prop) (fun n => by fun_prop)

lemma upper_measurable (M j : ℕ) (A B X : ℝ) : Measurable (upper M j A B X) := by
  unfold upper
  refine moving (by fun_prop) fun n => Measurable.const_mul ?_ _
  unfold upperSlot
  by_cases h : M ∣ n
  · simp only [h,ite_true]
    exact (carryAvg_measurable M A B).comp (show Measurable (fun u : ℝ => n*u) by fun_prop)
  · simp only [h,ite_false]
    exact (carry_measurable _ A B).comp (show Measurable (fun u : ℝ => n*u) by fun_prop)

lemma ordinaryUpper_measurable (A B X : ℝ) : Measurable (ordinaryUpper A B X) := by
  unfold ordinaryUpper
  refine moving (by fun_prop) fun n => Measurable.const_mul ?_ _
  exact (carry_measurable 0 A B).comp (show Measurable (fun u : ℝ => n*u) by fun_prop)

theorem Slot.finite_measurable (s : Slot) (A B X : ℝ) : Measurable (s.finite A B X) := by
  have ho (D : ℝ) := ordinaryLow_measurable.comp (show Measurable (fun u : ℝ => D*u) by fun_prop)
  unfold finite
  by_cases h : s.M = 1
  · simp only [h,ite_true]
    exact (((ho A).sub (ho B)).sub (ho (A-B))).neg.sub (ordinaryUpper_measurable A B X)
  · simp only [h,ite_false]
    have hc := ((carry_measurable (label s.M s.j) A B).sub (carryAvg_measurable s.M A B)).const_mul (log s.M)
    have hl := ((lower_measurable s.M s.j A A).sub (lower_measurable s.M s.j A B)).sub (ho (A-B))
    exact (hc.sub hl).sub (upper_measurable s.M s.j A B X)

end
end Erdos137.Shift
#print axioms Erdos137.Shift.Slot.finite_measurable
