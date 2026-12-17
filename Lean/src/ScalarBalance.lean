import ScalarClip

/- Dot products on the auxiliary sources minus those on the auxiliary
sinks, for the common-flag exchanges. In the same class both factors
move on one copy. For distinct classes, each factor changes on its own
copy with the other at the exterior floor or ceiling. -/
namespace Erdos137.Scalar
open Finset
noncomputable section

def auxDelta (same : Bool) (t a u b : ℝ) (h w x : ℕ) : ℝ :=
  let p := min (x:ℝ) h
  let q := min (x:ℝ) (h+w)
  if same then
    ((t+a*q)*(u+b*q) - (t+a*p)*(u+b*p)) +
    ((t-a*q)*(u-b*q) - (t-a*p)*(u-b*p))
  else
    ((t+a*q)*(u-b*h) - (t+a*p)*(u-b*h)) +
    ((t-a*q)*(u+b*(h+w)) - (t-a*p)*(u+b*(h+w))) +
    ((u+b*q)*(t-a*h) - (u+b*p)*(t-a*h)) +
    ((u-b*q)*(t+a*(h+w)) - (u-b*p)*(t+a*(h+w)))

def pairedDelta (same : Bool) (a b : ℝ) (h x : ℕ) :=
  (if same then 2 else -2 : ℝ)*a*b*(min (x:ℝ) h)^2

theorem aux_step (same : Bool) (t a u b : ℝ) (h w x : ℕ) :
    auxDelta same t a u b h w x + (if same then 0 else clipIncrement a b h w x) =
      pairedDelta same a b (h+w) x - pairedDelta same a b h x := by
  unfold auxDelta pairedDelta clipIncrement
  rw [Nat.cast_add]
  cases same <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> ring

theorem aux_column (same : Bool) (t a u b : ℝ) (r w x : ℕ) :
    (∑ j ∈ range r, (auxDelta same t a u b (j*w) w x +
        (if same then 0 else clipIncrement a b (j*w) w x))) =
      pairedDelta same a b (r*w) x := by
  induction r with
  | zero => simp [pairedDelta]
  | succ r ih =>
    rw [sum_range_succ,ih,aux_step,Nat.succ_mul]
    ring

def auxNet (same : Bool) (t a u b : ℝ) (r w : ℕ) :=
  ∑ j ∈ range r, ∑ x ∈ range (r*w+1), auxDelta same t a u b (j*w) w x

def surcharge (same : Bool) (a b : ℝ) (r w : ℕ) :=
  if same then 0 else ∑ j ∈ range r, ∑ x ∈ range (r*w+1), clipIncrement a b (j*w) w x

theorem balance (same : Bool) (t a u b : ℝ) (r w : ℕ) :
    auxNet same t a u b r w + surcharge same a b r w =
      index (2*(r*w))/2 * (if same then a*b else -(a*b)) := by
  have he : surcharge same a b r w =
      ∑ j ∈ range r, ∑ x ∈ range (r*w+1),
        (if same then 0 else clipIncrement a b (j*w) w x) := by
    cases same <;> simp [surcharge]
  rw [he,auxNet,← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  rw [sum_comm]
  simp_rw [aux_column]
  have hp (x : ℕ) (hx : x ∈ range (r*w+1)) : pairedDelta same a b (r*w) x =
      (if same then 2 else -2 : ℝ)*a*b*(x:ℝ)^2 := by
    rw [pairedDelta,min_eq_left (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hx) :
      (x:ℝ) ≤ (r*w:ℕ))]
  rw [sum_congr rfl hp,← mul_sum,sum_second,index]
  push_cast
  cases same <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> ring

theorem surcharge_bound (same : Bool) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (r w : ℕ) :
    4*(r:ℝ)^2*surcharge same a b r w ≤ a*b*index (2*(r*w)) := by
  rw [surcharge,← Nat.mul_assoc]
  split
  · rw [mul_zero,index]
    positivity
  · exact clip_bound a b ha hb r w

end
end Erdos137.Scalar
