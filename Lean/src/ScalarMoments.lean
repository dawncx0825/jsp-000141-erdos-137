import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/- Moment identities for the monomial orders in S §9.1 and §10.3.
The order `i` counts copies of the marked row in Sym^n. -/
namespace Erdos137.Scalar
open Finset Real
noncomputable section

def index (n : ℕ) : ℝ := (n:ℝ)*(n+1)*(n+2)/6
def centered (n i : ℕ) : ℝ := (i:ℝ)-n/2
def order (n : ℕ) (t a : ℝ) (i : ℕ) : ℝ := n*t+a*centered n i

theorem index_pos {n : ℕ} (hn : 0 < n) : 0 < index n := by
  unfold index
  positivity

theorem trace_lt {n : ℕ} (hn : 0 < n) : ((n:ℝ)+1)*n^2 < 6*index n := by
  unfold index
  have h : 0 < 2*(n:ℝ)*(n+1) := by positivity
  linarith

theorem sum_one (n : ℕ) (x : ℝ) :
    ∑ _i ∈ range (n+1), x = ((n:ℝ)+1)*x := by simp

theorem sum_first (n : ℕ) :
    ∑ i ∈ range (n+1), (i:ℝ) = n*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem sum_second (n : ℕ) :
    ∑ i ∈ range (n+1), (i:ℝ)^2 = n*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem centered_sum (n : ℕ) :
    ∑ i ∈ range (n+1), centered n i = 0 := by
  unfold centered
  rw [sum_sub_distrib,sum_first,sum_one]
  ring

theorem centered_sq (n : ℕ) :
    ∑ i ∈ range (n+1), (centered n i)^2 = index n/2 := by
  simp_rw [centered, sub_sq, mul_right_comm (2:ℝ) _ ((n:ℝ)/2)]
  rw [sum_add_distrib,sum_sub_distrib,sum_second,← mul_sum,sum_first,sum_one]
  unfold index
  ring

theorem order_sum (n : ℕ) (t a : ℝ) :
    ∑ i ∈ range (n+1), order n t a i = ((n:ℝ)+1)*(n*t) := by
  unfold order
  rw [sum_add_distrib,sum_one,← mul_sum,centered_sum,mul_zero,add_zero]

theorem order_pair (n : ℕ) (t a u b : ℝ) :
    ∑ i ∈ range (n+1), order n t a i * order n u b i =
      ((n:ℝ)+1)*(n*t)*(n*u)+index n*a*b/2 := by
  have h (i : ℕ) : order n t a i * order n u b i =
      (n:ℝ)*t*(n*u) + (n*t*b+n*u*a)*centered n i + a*b*(centered n i)^2 := by
    unfold order
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,sum_one,← mul_sum,← mul_sum,
    centered_sum,centered_sq]
  ring

theorem order_sq (n : ℕ) (t a : ℝ) :
    ∑ i ∈ range (n+1), (order n t a i)^2 =
      ((n:ℝ)+1)*(n*t)^2+index n*a^2/2 := by
  simp_rw [sq,order_pair]
  ring

theorem order_index (n : ℕ) (t a : ℝ) :
    ∑ i ∈ range (n+1), order n t a i * (2*i-n:ℝ) = index n*a := by
  have h (i : ℕ) : order n t a i * (2*i-n:ℝ) =
      2*order n t a i * order n 0 1 i := by
    simp [order,centered]
    ring
  simp_rw [h,mul_assoc (2:ℝ)]
  rw [← mul_sum,order_pair]
  ring

theorem order_reflect (n : ℕ) (t a : ℝ) (i : ℕ) (hi : i ≤ n) :
    order n t a i + order n t a (n-i) = 2*n*t := by
  unfold order centered
  rw [Nat.cast_sub hi]
  ring

theorem order_symmetric (n : ℕ) (t a : ℝ) (f : ℕ → ℝ)
    (hf : ∀ i ≤ n, f (n-i) = f i) :
    ∑ i ∈ range (n+1), order n t a i * f i =
      n*t*∑ i ∈ range (n+1), f i := by
  have h : ∑ i ∈ range (n+1), order n t a (n-i) * f (n-i) =
      ∑ i ∈ range (n+1), order n t a i * f i := by
    simpa using sum_range_reflect (fun i => order n t a i * f i) (n+1)
  have he : (∑ i ∈ range (n+1), order n t a i * f i) +
      (∑ i ∈ range (n+1), order n t a (n-i) * f (n-i)) =
      2*n*t*∑ i ∈ range (n+1), f i := by
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hl := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [hf i hl,← add_mul,order_reflect n t a i hl]
  linarith

def logBinom (n i : ℕ) : ℝ := -log (n.choose i)/2
def gs (n : ℕ) (L : ℝ) (i : ℕ) : ℝ := (2*i-n:ℝ)*L+logBinom n i

theorem gs_weighted (n : ℕ) (t a L : ℝ) :
    ∑ i ∈ range (n+1), order n t a i * gs n L i =
      index n*a*L+n*t*∑ i ∈ range (n+1), logBinom n i := by
  have h (i : ℕ) (hi : i ≤ n) : logBinom n (n-i) = logBinom n i := by
    unfold logBinom
    rw [Nat.choose_symm hi]
  simp_rw [gs,mul_add,← mul_assoc _ _ L]
  rw [sum_add_distrib,← sum_mul,order_index,order_symmetric n t a _ h]

theorem flag_weighted (n : ℕ) (w L : ℝ) :
    ∑ i ∈ range (n+1), w*centered n i * gs n L i = index n*w*L := by
  simpa [order] using gs_weighted n 0 w L

/-- A rank-two step with pivot x and contact z contributes this total
across the n offsets of the corresponding symmetric step. -/
theorem pivot_step (n : ℕ) (x z : ℝ) :
    ∑ i ∈ range (n+1), (i:ℝ)*(i*x+(n-i:ℝ)*(z-x)) =
      index n*(x-z/2)+((n:ℝ)+1)*(n/2:ℝ)^2*z := by
  have h (i : ℕ) : (i:ℝ)*(i*x+(n-i:ℝ)*(z-x)) =
      (2*x-z)*(i:ℝ)^2+n*(z-x)*i := by ring
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_first,sum_second]
  unfold index
  ring

end
end Erdos137.Scalar
