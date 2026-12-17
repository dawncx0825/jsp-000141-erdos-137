import PriceProjection
import ShiftBilinExpand

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  {a X : ℝ} (ha : 0 < a) (hx : a ≤ X)

theorem project_eval (T : Actual E) (j : ℕ) (u : ℝ) :
    Comb (fiber hζ j) (fun _ => (size hζ)⁻¹) ((project hζ T j).eval u)
      (fun g => (T g).eval u) := by
  rw [Comb,project,JumpTest.scale_eval,JumpTest.sum_eval,mul_sum]

include hm in
theorem fold_fiber {j : ℕ} {r : ℝ} {q : Gal(E/ℚ) → ℝ}
    (h : Comb (fiber hζ j) (fun _ => (size hζ)⁻¹) r q) :
    (∑ g ∈ fiber hζ j, q g) = size hζ * r := by
  rw [Comb,← mul_sum] at h
  rw [h,mul_inv_cancel_left₀ (fiber_pos hζ hm).ne']

def linked (a X : ℝ) (M n : ℕ) (L : ℕ → ℕ → ℝ) (H F : Rows) :=
  ∑ j ∈ tags M, ∑ i ∈ tags M, L i j * contact a X (H j).eval (F i).eval n

include hm ha hx in
theorem linked_left (n : ℕ) (L : ℕ → ℕ → ℝ) (F : Rows) (T : Actual E) :
    (∑ g, ∑ i ∈ tags M, L i (expo hζ g) * contact a X (T g).eval (F i).eval n) =
      size hζ * linked a X M n L (project hζ T) F := by
  rw [regroup hζ hm,linked,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  trans ∑ g ∈ fiber hζ j, L i j * contact a X (T g).eval (F i).eval n
  · exact sum_congr rfl fun g hg => by rw [(mem_filter.mp hg).2]
  · apply fold_fiber hζ hm
    apply Comb.left
    exact Comb.integral (down_eval _ _ _ ha hx) (fun g => down_eval _ _ _ ha hx)
      fun u => ((project_eval hζ T j u).right ((F i).eval (u/n))).div (u^2)

include hm ha hx in
theorem linked_right (n : ℕ) (L : ℕ → ℕ → ℝ) (F : Rows) (T : Actual E) :
    (∑ g, ∑ j ∈ tags M, L (expo hζ g) j * contact a X (F j).eval (T g).eval n) =
      size hζ * linked a X M n L F (project hζ T) := by
  rw [regroup hζ hm,linked]
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  trans ∑ g ∈ fiber hζ i, L i j * contact a X (F j).eval (T g).eval n
  · exact sum_congr rfl fun g hg => by rw [(mem_filter.mp hg).2]
  · apply fold_fiber hζ hm
    apply Comb.left
    exact Comb.integral (down_eval _ _ _ ha hx) (fun g => down_eval _ _ _ ha hx)
      fun u => ((project_eval hζ T i (u/n)).left ((F j).eval u)).div (u^2)

def galRank (a X : ℝ) (T : Actual E) := ∑ g, second a X (T g).eval
def galLog (a X : ℝ) (T : Actual E) := ∑ g, first a X (T g).eval

include hm ha hx in
theorem galRank_project (T : Actual E) :
    galRank a X T = size hζ * rankSum a X M (vals (project hζ T)) := by
  rw [galRank,regroup hζ hm,rankSum,mul_sum]
  refine sum_congr rfl fun j _ => fold_fiber hζ hm ?_
  exact Comb.integral (eval_second _ ha hx) (fun g => eval_second _ ha hx)
    fun u => (project_eval hζ T j u).div (u^2)

include hm ha hx in
theorem galLog_project (T : Actual E) :
    galLog a X T = size hζ * Pair.logSum a X M (vals (project hζ T)) := by
  rw [galLog,regroup hζ hm,Pair.logSum,mul_sum]
  refine sum_congr rfl fun j _ => fold_fiber hζ hm ?_
  exact Comb.integral (eval_first _ ha hx) (fun g => eval_first _ ha hx)
    fun u => (project_eval hζ T j u).div u

def galMoments (a X : ℝ) (S T : Actual E) :=
  (galRank a X S * galLog a X T + galLog a X S * galRank a X T) / Fintype.card Gal(E/ℚ)

include hm ha hx in
theorem galMoments_project [IsGalois ℚ E] (F : Rows) (T : Actual E) :
    galMoments a X (lift hζ F) T = size hζ * momentsForm M a X F (project hζ T) := by
  have hr : galRank a X (lift hζ F) = size hζ * rankSum a X M (vals F) :=
    collapse hζ hm (fun j => second a X (F j).eval)
  have hl : galLog a X (lift hζ F) = size hζ * Pair.logSum a X M (vals F) :=
    collapse hζ hm (fun j => first a X (F j).eval)
  rw [galMoments,hr,hl,galRank_project hζ hm ha hx,galLog_project hζ hm ha hx,degree hζ hm,
    momentsForm,div_mul_eq_div_div]
  have h := (fiber_pos hζ hm).ne'
  rw [← mul_div_assoc]
  congr 1
  field_simp
  <;> ring

end
end Erdos137.Price
#print axioms Erdos137.Price.linked_right
#print axioms Erdos137.Price.linked_left
