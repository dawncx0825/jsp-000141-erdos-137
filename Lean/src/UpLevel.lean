import UpThreshold

namespace Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Sink Module Submodule Finset
open scoped Classical
noncomputable section
variable {S K J U : Type} [Field K] {N : ℕ}

theorem level_card {I : Type} [Fintype I] (q : I → ℕ) (m : ℕ) :
    (∑ i, level m (q i)) = (#{i | m+1 ≤ q i}:ℝ) := by
  unfold level
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem row_level (A : Matrix (Fin 2) (Fin 2) K) (ha : A.det ≠ 0)
    (q : Fin (N+1) → ℕ) (m : ℕ) :
    (∑ i, level m (q i)) = (finrank K (rowLevel A q (m+1)):ℝ) := by
  rw [level_card,row_dimension A ha]

theorem block_sum (f : ℕ → ℝ) (b k : ℕ) :
    ∑ a ∈ range (b*k), f a = ∑ j : Fin b, ∑ i : Fin k, f (j.val*k+i.val) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Fin.sum_univ_eq_sum_range (fun i => f (b*k+i))]

theorem stack_level {ts : List (Row K S N)} {T : ℕ → Request S J U} (h : Stacked ts T)
    (n : ℕ) (hn : ts.length*(2*N+1) ≤ n) (s : S) (m : ℕ) :
    (∑ l ∈ range n, level m ((T l).orderAt s)) =
    (ts.map (fun X => (finrank K (X (s,m+1)):ℝ))).sum := by
  rw [← sum_subset (range_mono hn) (fun l _ hh => by
    rw [h.zero l (le_of_not_gt (mt mem_range.mpr hh))]; simp [level]),block_sum,sum_map]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨A,ha,hq⟩ := h.1 j.val j.isLt
  rw [List.get_eq_getElem,(hq s).2 (m+1)]
  exact row_level _ ha _ _

variable {D B : Type} [AddCommGroup B] [Module K B] [FiniteDimensional K B]

theorem main_level {L : S × ℕ → Submodule K B}
    {ts xs ys : List (Row K S N)} {T R : ℕ → Request S J U} (A : Setting K S D)
    (hi : Erdos137.Scalar.Path L ⊤ ⊥ ts)
    (ho : Erdos137.Scalar.Path L ⊤ ⊥ (xs ++ A.levels N N N :: ys))
    (ht : Stacked ts T) (hr : Stacked (xs ++ ys) R)
    (n : ℕ) (hn : ts.length*(2*N+1) ≤ n) (hn' : (xs ++ ys).length*(2*N+1) ≤ n)
    (s : S) (m : ℕ) :
    (∑ l ∈ range n, (level m ((T l).orderAt s) - level m ((R l).orderAt s))) =
      ∑ i, level m (clipped N (A.t s) (A.a s) N N i) := by
  rw [sum_sub_distrib,stack_level ht n hn,stack_level hr n hn',path_total hi,← path_total ho,
    List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.map_append,List.sum_append,
    row_level _ (A.det (A.tag s))]
  unfold Setting.levels
  dsimp only
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.main_level
