import ScalarCellKernel

namespace Erdos137.Scalar.Core
open Erdos137.Relative Erdos137.Mixed Real Finset
noncomputable section
variable {X : ℕ}

def same (f : Cell X → ℝ) :=
  (∑ i, diag i*(f i)^2) - ∑ i, ∑ j, gap i j * (f i * f j)

def reflection (f : Cell X → ℝ) :=
  ∑ i, ∑ j, reflect i j * (f i * f j)

theorem same_eq (f : Cell X → ℝ) :
    same f = ((∑ i, (base (hi i)-base (lo i))*(f i)^2)/2 +
      (∑ i, ∑ j, rect near i j*(f i*f j))/4) := by
  unfold same
  rw [← sum_sub_distrib,Finset.sum_div,Finset.sum_div,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he (j : Cell X) : gap i j * (f i * f j) =
      (if i = j then rect near i i*(f i)^2/4 else 0) - rect near i j*(f i*f j)/4 := by
    by_cases h : i=j
    · subst j; simp [gap,sq]
    · simp only [gap,h,ite_false]; ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ i),← Finset.sum_div]
  unfold diag
  ring

theorem same_marked (hX : 9 ≤ X) : same (X:=X) cellA = sameCharge := by
  rw [same_eq,telescope hX base (fun x => x^2) (by simp),twice hX,mark_expand]
  unfold sameCharge
  dsimp only
  rw [near_symm (3/10) 1 (3/25) (3/10),
    near_gap (by norm_num : (3:ℝ)/25 ≤ 3/10) le_rfl (by norm_num : (3:ℝ)/10 ≤ 1),
    near_self (by norm_num : (3:ℝ)/25 ≤ 3/10),near_self (by norm_num : (3:ℝ)/10 ≤ 1),
    diagonal_eq _ (by norm_num) (by norm_num),diagonal_eq _ (by norm_num) (by norm_num)]
  unfold weighted base
  ring

theorem reflection_marked (hX : 9 ≤ X) : reflection (X:=X) cellA = pairCharge/2 := by
  have h (f : Cell X → ℝ) :
      reflection f = (∑ i, ∑ j, rect opp i j*(f i*f j))/4 := by
    unfold reflection reflect
    simp_rw [div_mul_eq_mul_div,Finset.sum_div]
  rw [h,twice hX,mark_expand]
  unfold pairCharge
  dsimp only
  rw [opp_eq (by norm_num) (by norm_num) (by norm_num),
      opp_eq (by norm_num) (by norm_num) (by norm_num),
      opp_eq (by norm_num) (by norm_num) (by norm_num),
      opp_eq (by norm_num) (by norm_num) (by norm_num)]
  ring

theorem pair_nonneg : 0 ≤ pairCharge := by
  have h : 0 ≤ reflection (X:=9) cellA := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (reflect_nonneg ..) ?_
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [reflection_marked le_rfl] at h
  linarith

end
end Erdos137.Scalar.Core
