import ShiftPairMap

namespace Erdos137.Shift.Pair
open Finset
noncomputable section
variable {M : ℕ} {a A B : ℝ}

def moved (hM : M.Prime) (c : (ZMod M)ˣ) (a A B : ℝ) (J : ℕ → JumpTest) (X : ℝ) :=
  (∑ i ∈ (tags M).attach, (slot (Or.inr hM) (relabel hM c i)).archCost (J i.val) a A B X) +
  polarized a X M (fun i => (J i).eval) (move c (profile M A B)) +
  rankMoment M A B X * logSum a X M (fun i => (J i).eval) +
  logMoment M A B X * rankSum a X M (fun i => (J i).eval)

theorem moved_map (hM : M.Prime) (c : (ZMod M)ˣ) (a A B X : ℝ) {J T : ℕ → JumpTest}
    (h : ∀ i : ↥(tags M), J i.val = T (relabel hM c i).val) :
    moved hM c a A B J X = paired (Or.inr hM) a A B T X := by
  have he (i : ↥(tags M)) : (J i.val).eval = (T (relabel hM c i).val).eval := by rw [h]
  have hp := polarized_map (w:=fun i => (J i).eval) (v:=fun i => (T i).eval)
    hM c a X he (move_eq hM c (profile M A B))
  have hl : logSum a X M (fun i => (J i).eval) = logSum a X M (fun i => (T i).eval) :=
    tags_map hM c fun i => congrArg (first a X) (he i)
  have hr : rankSum a X M (fun i => (J i).eval) = rankSum a X M (fun i => (T i).eval) :=
    tags_map hM c fun i => congrArg (second a X) (he i)
  rw [moved,paired,hp,hl,hr]
  congr 3
  refine attach_map hM c fun i => ?_
  rw [h]

theorem moved_both (hM : M.Prime) (c : (ZMod M)ˣ) (a A B X : ℝ) (J : ℕ → JumpTest) :
    moved hM c a A B (move c J) X = paired (Or.inr hM) a A B J X :=
  moved_map hM c a A B X (move_eq hM c J)

theorem moved_eq (hM : M.Prime) (c : (ZMod M)ˣ) (a A B X : ℝ) (J : ℕ → JumpTest) :
    moved hM c a A B J X = paired (Or.inr hM) a A B (move c⁻¹ J) X := by
  refine moved_map hM c a A B X fun i => ?_
  rw [move_eq hM c⁻¹]
  exact congrArg (fun j : ↥(tags M) => J j.val) ((relabel hM c).symm_apply_apply i).symm

theorem balanced_moved (hM : M.Prime) (c : (ZMod M)ˣ) (ha : 0 < a)
    (hs : M*A*a ≤ 1) (hb : 0 < B) (hA : B < A) (J : ℕ → JumpTest)
    (hw : ∀ j ∈ tags M, ∃ K, ∀ u, 0 < u → |(J j).eval u| ≤ K)
    (hz : ∀ j ∈ tags M, ∀ u, 0 < u → u < a → (J j).eval u = 0) :
    Balanced (moved hM c a A B J) := by
  rw [show moved hM c a A B J = paired (Or.inr hM) a A B (move c⁻¹ J) from
    funext fun X => moved_eq hM c a A B X J]
  refine balanced_pair _ ha hs hb hA _ ?_ ?_
  · intro j hj
    have h := move_eq hM c⁻¹ J ⟨j,hj⟩
    change move c⁻¹ J j = _ at h
    rw [h]
    exact hw _ (relabel hM c⁻¹ ⟨j,hj⟩).property
  · intro j hj
    have h := move_eq hM c⁻¹ J ⟨j,hj⟩
    change move c⁻¹ J j = _ at h
    rw [h]
    exact hz _ (relabel hM c⁻¹ ⟨j,hj⟩).property

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.moved_eq
#print axioms Erdos137.Shift.Pair.balanced_moved
