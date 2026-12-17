import ShiftBilinOps

namespace Erdos137.Shift.Pair
open Finset
noncomputable section
variable {M : ℕ} {Y : ℝ} {J S : Type} [Fintype J] [Fintype S]

def weighted (U : J → Rows) (b : J → ℕ) : Rows :=
  fun j => JumpTest.sum univ (fun z => JumpTest.scale (b z) (U z j))

def mixedRows (U : J → Rows) (V : S → Rows) (b : J → ℕ) (f : S → ℕ) : Rows :=
  fun j => (weighted U b j).plus (weighted V f j)

def normPair (M : ℕ) (Y : ℝ) (F G : Rows) := bilin M 1 Y F G / (2*(tags M).card)

variable (M) (hy : 1 ≤ Y) (U : J → Rows) (V : S → Rows) (b : J → ℕ) (f : S → ℕ)

theorem weighted_expansion : Expansion univ (fun i => (b i:ℝ)) (weighted U b) U :=
  ⟨by simp [weighted],by simp [weighted]⟩

include hy

theorem weighted_pair :
    normPair M Y (weighted U b) (weighted V f) =
      ∑ j, ∑ s, (b j:ℝ)*f s*normPair M Y (U j) (V s) := by
  unfold normPair
  rw [(weighted_expansion U b).linear M one_pos hy,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [bilin_comm,(weighted_expansion V f).linear M one_pos hy,mul_sum,sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [bilin_comm]
  ring

theorem weighted_cost : W M 1 Y (weighted U b) =
    ∑ j, ∑ i, (b j:ℝ)*b i*normPair M Y (U j) (U i) :=
  weighted_pair M hy U U b b

theorem weighted_cz : W M 1 Y (weighted U 0) = 0 := by
  simp [weighted_cost M hy U]

theorem weighted_cs (Z : ℕ) :
    W M 1 Y (weighted U (fun i => Z*b i)) = Z^2*W M 1 Y (weighted U b) := by
  rw [weighted_cost M hy,weighted_cost M hy]
  simp only [mul_sum,Nat.cast_mul]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem mixed_cost : W M 1 Y (mixedRows U V b f) =
    W M 1 Y (weighted U b) + W M 1 Y (weighted V f) +
      ∑ j, ∑ s, (2*(b j:ℝ)*f s)*normPair M Y (U j) (V s) := by
  unfold mixedRows
  rw [W_plus M one_pos hy]
  congr 1
  rw [show bilin M 1 Y (weighted U b) (weighted V f) / (tags M).card =
      2*normPair M Y (weighted U b) (weighted V f) by unfold normPair; ring,
      weighted_pair M hy]
  simp only [mul_sum,mul_assoc]

theorem mixed_zero : W M 1 Y (mixedRows U V b 0) = W M 1 Y (weighted U b) := by
  simp [mixed_cost M hy,weighted_cz M hy]

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.weighted_cost
#print axioms Erdos137.Shift.Pair.mixed_cost
