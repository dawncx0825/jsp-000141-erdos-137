import ScalarDifferences

namespace Erdos137.Scalar.Core
open Erdos137.Relative Erdos137.Mixed Real Finset
noncomputable section
variable {X : ℕ}

def diag (i : Cell X) := (base (hi i)-base (lo i))/2 + rect near i i/4
def gap (i j : Cell X) := if i=j then 0 else -rect near i j/4
def reflect (i j : Cell X) := rect opp i j/4

theorem endpoints (s : Cell X) :
    1/((s.1.val:ℝ)+1) ≤ lo s ∧ lo s ≤ hi s ∧ hi s ≤ 1/(s.1.val:ℝ) := by
  obtain ⟨⟨j,h⟩,b⟩ := s
  have hl := cell_width_nonneg (mem_Ico.mp h).1 false
  have hr := cell_width_nonneg (mem_Ico.mp h).1 true
  simp only [cellWidth,Bool.false_eq_true,ite_false,ite_true,sub_nonneg] at hl hr
  simp only [one_div] at hl hr
  cases b <;> simp [lo,hi,lower,upper,hl,hr]

theorem pos (s : Cell X) : 0 < lo s :=
  lt_of_lt_of_le (by positivity) (endpoints s).1

theorem separate {i j : Cell X} (hne : i ≠ j) :
    hi i ≤ lo j ∨ hi j ≤ lo i := by
  have h (s t : Cell X) (hl : t.1.val < s.1.val) : hi s ≤ lo t :=
    (endpoints s).2.2.trans ((one_div_le_one_div_of_le (by positivity)
      (show (t.1.val:ℝ)+1 ≤ s.1.val by exact_mod_cast hl)).trans (endpoints t).1)
  rcases lt_trichotomy i.1.val j.1.val with hij|hij|hij
  · exact .inr (h j i hij)
  · obtain ⟨i,b⟩ := i
    obtain ⟨j,c⟩ := j
    have he : i = j := Subtype.ext hij
    subst j
    cases b <;> cases c <;> simp_all [hi,lo,upper,lower]
  · exact .inl (h i j hij)

theorem diag_eq (i : Cell X) (r : ℝ) :
    diag i*r^2 = bandDiagonal (lo i) (hi i) r := by
  have h := (endpoints i).2.1
  unfold diag rect base
  rw [near_self h,diagonal_eq r (pos i).le h]
  ring

theorem gap_nonneg (i j : Cell X) : 0 ≤ gap i j := by
  have h (s t : Cell X) (he : hi s ≤ lo t) : rect near s t ≤ 0 := by
    rw [rect,near_gap (endpoints s).2.1 he (endpoints t).2.1,neg_nonpos]
    apply intervalIntegral.integral_nonneg (endpoints s).2.1
    intro u hu
    apply intervalIntegral.integral_nonneg (endpoints t).2.1
    intro v hv
    exact inv_nonneg.mpr (sub_nonneg.mpr (hu.2.trans (he.trans hv.1)))
  unfold gap
  split
  · exact le_rfl
  · rename_i hn
    apply div_nonneg _ (by norm_num)
    rw [neg_nonneg]
    rcases separate hn with hh|hh
    · exact h i j hh
    · rw [rect,near_symm]
      exact h j i hh

theorem reflect_nonneg (i j : Cell X) : 0 ≤ reflect i j := by
  have hp := add_nonneg (pos i).le (pos j).le
  unfold reflect rect
  rw [opp_eq (endpoints i).2.1 hp (endpoints j).2.1]
  apply div_nonneg _ (by norm_num)
  apply intervalIntegral.integral_nonneg (endpoints i).2.1
  intro u hu
  apply intervalIntegral.integral_nonneg (endpoints j).2.1
  intro v hv
  exact inv_nonneg.mpr (hp.trans (add_le_add hu.1 hv.1))

end
end Erdos137.Scalar.Core
