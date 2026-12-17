import UpLevel

namespace Erdos137.Up
open Finset
noncomputable section

theorem expand_level (f : ℕ → ℝ) (hf : f 0 = 0) {a N : ℕ} (ha : a ≤ N) :
    f a = ∑ m ∈ range N, (f (m+1) - f m)*level m a := by
  rw [← sum_subset (range_mono ha) (fun m _ h => by
    rw [level,ite_eq_right (mt mem_range.mpr h),mul_zero])]
  exact (by rw [sum_range_sub,hf,sub_zero] : f a = ∑ m ∈ range a, (f (m+1)-f m)).trans
    (sum_congr rfl fun m h => by rw [level,ite_eq_left (mem_range.mp h),mul_one])

theorem transform {I J : Type} [Fintype I] [Fintype J] (p q : I → ℕ) (a : J → ℕ)
    (h : ∀ m, (∑ i, (level m (p i) - level m (q i))) = ∑ j, level m (a j))
    (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ i, (f (p i) - f (q i))) = ∑ j, f (a j) := by
  let N := univ.sup p + univ.sup q + univ.sup a
  have hp (i : I) : p i ≤ N := by
    have := le_sup (f:=p) (mem_univ i)
    unfold N
    omega
  have hq (i : I) : q i ≤ N := by
    have := le_sup (f:=q) (mem_univ i)
    unfold N
    omega
  have ha (j : J) : a j ≤ N := by
    have := le_sup (f:=a) (mem_univ j)
    unfold N
    omega
  simp_rw [fun i => expand_level f hf (hp i),fun i => expand_level f hf (hq i),
    fun j => expand_level f hf (ha j),← sum_sub_distrib,← mul_sub]
  rw [sum_comm,sum_comm (s:= (univ : Finset J))]
  simp_rw [← mul_sum,h]

end
end Erdos137.Up
#print axioms Erdos137.Up.transform
