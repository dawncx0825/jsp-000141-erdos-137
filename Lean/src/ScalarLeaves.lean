import ScalarInput

namespace Erdos137.Scalar
open Module Submodule Matrix
noncomputable section
variable {K S V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem leaf_center (xs ys : List (S → Submodule K V)) (X : S → Submodule K V) :
    leafAt (xs ++ X :: ys) ys.length = X := by
  rw [leafAt,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.getElem?_append_right (show ys.reverse.length ≤ ys.length by simp)]
  simp

theorem leaf_side (xs ys : List (S → Submodule K V)) (X : S → Submodule K V)
    (j : ℕ) (hj : j < (xs ++ X :: ys).length) (hn : j ≠ ys.length) :
    leafAt (xs ++ X :: ys) j ∈ xs ++ ys := by
  rw [leafAt,List.reverse_append,List.reverse_cons,List.append_assoc]
  rcases lt_or_gt_of_ne hn with h|h
  · have hy : j < ys.reverse.length := by simpa using h
    rw [List.getElem?_append_left hy,List.getElem?_eq_getElem hy,Option.getD_some]
    exact List.mem_append.mpr (.inr (List.mem_reverse.mp (List.getElem_mem hy)))
  · have hy : ys.reverse.length < j := by simpa using h
    rw [List.getElem?_append_right hy.le]
    simp only [List.length_append,List.length_cons] at hj
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (show j-ys.reverse.length ≠ 0 by omega)
    have hx : k < xs.reverse.length := by simp only [List.length_reverse] at *; omega
    rw [hk]
    simp only [List.singleton_append,List.getElem?_cons_succ,List.getElem?_eq_getElem hx,
      Option.getD_some]
    exact List.mem_append.mpr (.inl (List.mem_reverse.mp (List.getElem_mem hx)))

end
end Erdos137.Scalar
