import ShiftBilinLinear

namespace Erdos137.Shift.Pair
open Real Finset
noncomputable section
variable {ι : Type*} (M : ℕ) {a X : ℝ} (ha : 0 < a) (hx : a ≤ X)
include ha hx

theorem bilin_sum_left (s : Finset ι) (q : ι → Rows) (G : Rows) :
    bilin M a X (fun j => JumpTest.sum s (fun i => q i j)) G =
      ∑ i ∈ s, bilin M a X (q i) G := by
  have h : Expansion s (fun _ => 1) (fun j => JumpTest.sum s (fun i => q i j)) q :=
    ⟨by simp,by simp⟩
  simpa using h.linear M ha hx G

theorem bilin_sum_right (F : Rows) (s : Finset ι) (q : ι → Rows) :
    bilin M a X F (fun j => JumpTest.sum s (fun i => q i j)) =
      ∑ i ∈ s, bilin M a X F (q i) := by
  rw [bilin_comm,bilin_sum_left M ha hx]
  exact sum_congr rfl fun i _ => bilin_comm M a X (q i) F

theorem bilin_scale_left (c : ℝ) (F G : Rows) :
    bilin M a X (fun j => JumpTest.scale c (F j)) G = c * bilin M a X F G := by
  have h : Expansion ({()} : Finset Unit) (fun _ => c) (fun j => JumpTest.scale c (F j))
      (fun _ => F) := ⟨by simp,by simp⟩
  simpa using h.linear M ha hx G

theorem bilin_scale_right (c : ℝ) (F G : Rows) :
    bilin M a X F (fun j => JumpTest.scale c (G j)) = c * bilin M a X F G := by
  rw [bilin_comm,bilin_scale_left M ha hx,bilin_comm]

theorem bilin_plus_left (F G H : Rows) :
    bilin M a X (fun j => (F j).plus (G j)) H = bilin M a X F H + bilin M a X G H := by
  have h : Expansion (univ : Finset Bool) (fun _ => 1) (fun j => (F j).plus (G j))
      (fun b => if b then F else G) := ⟨by simp [Fintype.sum_bool],by simp [Fintype.sum_bool]⟩
  simpa [Fintype.sum_bool] using h.linear M ha hx H

theorem bilin_plus_right (F G H : Rows) :
    bilin M a X F (fun j => (G j).plus (H j)) = bilin M a X F G + bilin M a X F H := by
  rw [bilin_comm,bilin_plus_left M ha hx,bilin_comm M a X G F,bilin_comm M a X H F]

theorem W_plus (F G : Rows) :
    W M a X (fun j => (F j).plus (G j)) =
      W M a X F + W M a X G + bilin M a X F G / (tags M).card := by
  rw [W,W,W,bilin_plus_left M ha hx,bilin_plus_right M ha hx,bilin_plus_right M ha hx,
    bilin_comm M a X G F]
  ring

theorem W_scale (c : ℝ) (F : Rows) :
    W M a X (fun j => JumpTest.scale c (F j)) = c^2 * W M a X F := by
  rw [W,W,bilin_scale_left M ha hx,bilin_scale_right M ha hx]
  ring

theorem W_weighted (s : Finset ι) (q : ι → Rows) (c : ι → ℝ) :
    W M a X (fun j => JumpTest.sum s (fun i => JumpTest.scale (c i) (q i j))) =
      (∑ i ∈ s, ∑ k ∈ s, c i * c k * bilin M a X (q i) (q k)) / (2*(tags M).card) := by
  unfold W
  let r : ι → Rows := fun i j => JumpTest.scale (c i) (q i j)
  rw [bilin_sum_left M ha hx s r]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [bilin_sum_right M ha hx _ s r]
  refine sum_congr rfl fun k _ => ?_
  unfold r
  rw [bilin_scale_left M ha hx,bilin_scale_right M ha hx,mul_assoc]

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.W_plus
#print axioms Erdos137.Shift.Pair.W_weighted
