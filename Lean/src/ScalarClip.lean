import ScalarMoments

/- The equal-envelope case of S §9.6. Restrict to positive even degrees
n=2*rounds*width, so all rounds have exactly the same integral width. -/
namespace Erdos137.Scalar
open Finset
noncomputable section

theorem reverse_pair (n : ℕ) (t a u b : ℝ) :
    ∑ i ∈ range (n+1), order n t a i * order n u b (n-i) =
      ((n:ℝ)+1)*(n*t)*(n*u)-index n*a*b/2 := by
  have he (i : ℕ) (hi : i ∈ range (n+1)) :
      order n t a i * order n u b (n-i) = order n t a i * order n u (-b) i := by
    unfold order centered
    rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
    ring
  rw [sum_congr rfl he,order_pair]
  ring

def clipIncrement (a b : ℝ) (h w x : ℕ) : ℝ :=
  let p := min (x:ℝ) h
  let q := min (x:ℝ) (h+w)
  (a*q-a*p)*((b*h-b*p)+(b*(h+w)-b*q)) +
    (b*q-b*p)*((a*h-a*p)+(a*(h+w)-a*q))

theorem clip_outside (a b : ℝ) (h w x : ℕ) (hx : x ≤ h ∨ h+w ≤ x) :
    clipIncrement a b h w x = 0 := by
  unfold clipIncrement
  rcases hx with hx|hx
  · rw [min_eq_left (by exact_mod_cast hx : (x:ℝ) ≤ h),
      min_eq_left (by exact_mod_cast (show x ≤ h+w by omega) : (x:ℝ) ≤ h+w)]
    ring
  · rw [min_eq_right (by exact_mod_cast (show h ≤ x by omega) : (h:ℝ) ≤ x),
      min_eq_right (by exact_mod_cast hx : (h:ℝ)+w ≤ x)]
    ring

theorem clip_inside (a b : ℝ) (h w k : ℕ) (hk : k ≤ w) :
    clipIncrement a b h w (h+k) = 2*a*b*((w:ℝ)*k-(k:ℝ)^2) := by
  rw [clipIncrement,Nat.cast_add,min_eq_right (by simp : (h:ℝ) ≤ h+k),
    min_eq_left (by exact_mod_cast Nat.add_le_add_left hk h : (h:ℝ)+k ≤ h+w)]
  ring

theorem clip_round (a b : ℝ) (h w N : ℕ) (hN : h+w ≤ N) :
    ∑ x ∈ range (N+1), clipIncrement a b h w x = a*b*w*((w:ℝ)^2-1)/3 := by
  have hs : Ico h (h+w+1) ⊆ range (N+1) := by
    intro x hx
    rw [mem_Ico] at hx
    rw [mem_range]
    omega
  rw [← sum_subset hs (f:=clipIncrement a b h w) (by
    intro x _ hx
    rw [mem_Ico] at hx
    exact clip_outside a b h w x (by omega)),sum_Ico_eq_sum_range,
    show h+w+1-h=w+1 by omega]
  rw [sum_congr rfl (fun k hk => clip_inside a b h w k (Nat.le_of_lt_succ (mem_range.mp hk))),
    ← mul_sum,sum_sub_distrib,← mul_sum,sum_first,sum_second]
  ring

theorem clip_total (a b : ℝ) (r w : ℕ) :
    (∑ j ∈ range r, ∑ x ∈ range (r*w+1), clipIncrement a b (j*w) w x) =
      r*(a*b*w*((w:ℝ)^2-1)/3) := by
  have h (j : ℕ) (hj : j ∈ range r) : j*w+w ≤ r*w := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right w (mem_range.mp hj)
  rw [sum_congr rfl (fun j hj => clip_round a b _ _ _ (h j hj)),sum_const,card_range,
    nsmul_eq_mul]

theorem clip_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (r w : ℕ) :
    4*(r:ℝ)^2*(∑ j ∈ range r, ∑ x ∈ range (r*w+1), clipIncrement a b (j*w) w x)
       ≤ a*b*index (2*r*w) := by
  rw [clip_total,index]
  push_cast
  have h : 0 ≤ a*b*(4*(r:ℝ)^3*w/3+2*(r:ℝ)^2*w^2+2*(r:ℝ)*w/3) := by positivity
  linarith only [h]

end
end Erdos137.Scalar
