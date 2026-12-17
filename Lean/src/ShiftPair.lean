import ShiftPairRow

namespace Erdos137.Shift.Pair
open Real Finset MeasureTheory
open scoped ArithmeticFunction
noncomputable section
variable {M : ℕ} {a X A B : ℝ} {f w : ℕ → ℝ → ℝ}

def directed (a X : ℝ) (M : ℕ) (w f : ℕ → ℝ → ℝ) :=
  ∑ j ∈ tags M, downRow a X M w f j

def polarized (a X : ℝ) (M : ℕ) (w f : ℕ → ℝ → ℝ) :=
  (∑ j ∈ tags M, diagRow a X M w f j) - directed a X M w f - directed a X M f w

def rowPair (a X : ℝ) (M : ℕ) (w f : ℕ → ℝ → ℝ) (j : ℕ) :=
  diagRow a X M w f j - downRow a X M w f j - upRow a X M w f j

theorem reverse (a X : ℝ) (M : ℕ) (w f : ℕ → ℝ → ℝ) :
    ∑ i ∈ tags M, upRow a X M w f i = directed a X M f w := by
  unfold directed upRow downRow
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun n _ => sum_comm

theorem eval_slot (hM : M=1 ∨ M.Prime) (j : ↥(tags M)) (ha : 0 < a) (hx : a ≤ X)
    (hs : M*A*a ≤ 1) (hb : 0 < B) (hA : B < A) (hw : Test a X (w j.val)) :
    Eval a X (fun u => w j.val u * (slot hM j).finite A B X u / u^2)
      (rowPair a X M w (profile M A B) j.val) := by
  have hf := fun i (hi : i ∈ tags M) => profile_test hi hb hA hs X
  have he := ((eval_same ha hx hw hf).sub (eval_low ha hx hw hf)).sub (eval_high ha hx hw hf)
  have eq (u : ℝ) (hu : a ≤ u) (hu' : u ≤ X) :
      w j.val u * (slot hM j).finite A B X u / u^2 =
        w j.val u * same M (profile M A B) j.val u / u^2 -
        w j.val u * lowSum a X M (profile M A B) j.val u / u^2 -
        w j.val u * highSum a X M (profile M A B) j.val u / u^2 := by
    rw [slot_action hM j ha hs hb hA hu hu',action,mul_sub,mul_sub,sub_div,sub_div]
  constructor
  · apply he.int.congr_uIoo
    rw [Set.uIoo_of_le hx]
    exact fun u hu => (eq u hu.1.le hu.2.le).symm
  · refine Eq.trans (intervalIntegral.integral_congr ?_) he.val
    rw [Set.uIcc_of_le hx]
    exact fun u hu => eq u hu.1 hu.2

theorem finite_pair (hM : M=1 ∨ M.Prime) (ha : 0 < a) (hx : a ≤ X)
    (hs : M*A*a ≤ 1) (hb : 0 < B) (hA : B < A) (hw : ∀ j ∈ tags M, Test a X (w j)) :
    (∑ j ∈ (tags M).attach, ∫ u in a..X, w j.val u * (slot hM j).finite A B X u / u^2) =
      polarized a X M w (profile M A B) := by
  trans ∑ j ∈ (tags M).attach, rowPair a X M w (profile M A B) j.val
  · exact sum_congr rfl fun j _ => (eval_slot hM j ha hx hs hb hA (hw j.val j.property)).val
  rw [sum_attach (tags M) (rowPair a X M w (profile M A B))]
  unfold rowPair polarized
  rw [sum_sub_distrib,sum_sub_distrib,reverse]
  rfl

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.finite_pair
