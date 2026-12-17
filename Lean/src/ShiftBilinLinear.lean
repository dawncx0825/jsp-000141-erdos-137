import ShiftBilinExpand

namespace Erdos137.Shift.Pair
open Real Finset MeasureTheory
noncomputable section
variable {ι : Type*} {s : Finset ι} {c : ι → ℝ} {F : Rows} {q : ι → Rows} {a X : ℝ}

namespace Expansion
variable (h : Expansion s c F q)
include h

lemma eval (j : ℕ) (u : ℝ) :
    Comb s c ((F j).eval u) (fun i => (q i j).eval u) := h.val j u

lemma rank (M : ℕ) (ha : 0 < a) (hx : a ≤ X) :
    Comb s c (rankSum a X M (vals F)) (fun i => rankSum a X M (vals (q i))) := by
  unfold rankSum vals
  refine Comb.sum _ fun j _ => ?_
  exact Comb.integral (eval_second (F j) ha hx) (fun i => eval_second (q i j) ha hx)
    fun u => (h.eval j u).div (u^2)

lemma logs (M : ℕ) (ha : 0 < a) (hx : a ≤ X) :
    Comb s c (logSum a X M (vals F)) (fun i => logSum a X M (vals (q i))) := by
  unfold logSum vals
  refine Comb.sum _ fun j _ => ?_
  exact Comb.integral (eval_first (F j) ha hx) (fun i => eval_first (q i j) ha hx)
    fun u => (h.eval j u).div u

lemma direct_left (M : ℕ) (ha : 0 < a) (hx : a ≤ X) (G : Rows) :
    Comb s c (directed a X M (vals F) (vals G))
      (fun i => directed a X M (vals (q i)) (vals G)) := by
  unfold directed downRow vals
  exact Comb.sum _ fun j _ => Comb.sum _ fun n _ => Comb.sum _ fun k _ =>
    (h.contact_left ha hx j (G k) n).left _

lemma direct_right (M : ℕ) (ha : 0 < a) (hx : a ≤ X) (G : Rows) :
    Comb s c (directed a X M (vals G) (vals F))
      (fun i => directed a X M (vals G) (vals (q i))) := by
  unfold directed downRow vals
  exact Comb.sum _ fun j _ => Comb.sum _ fun n _ => Comb.sum _ fun k _ =>
    (h.contact_right ha hx k (G j) n).left _

lemma diag (M : ℕ) (ha : 0 < a) (hx : a ≤ X) (G : Rows) :
    Comb s c (∑ j ∈ tags M, diagRow a X M (vals G) (vals F) j)
      (fun i => ∑ j ∈ tags M, diagRow a X M (vals G) (vals (q i)) j) := by
  unfold diagRow vals
  exact Comb.sum _ fun j _ => Comb.sum _ fun k _ => (h.contact_right ha hx k (G j) 1).left _

lemma arch (M : ℕ) (a X : ℝ) (G : Rows) :
    Comb s c (archForm M a X F G) (fun i => archForm M a X (q i) G) := by
  unfold archForm
  refine Comb.sum _ fun j _ => Comb.add ?_ ?_
  · exact h.ends _ _ _ _
  · exact h.ends _ _ _ _

theorem linear (M : ℕ) (ha : 0 < a) (hx : a ≤ X) (G : Rows) :
    bilin M a X F G = ∑ i ∈ s, c i * bilin M a X (q i) G := by
  have hp := ((h.diag M ha hx G).sub (h.direct_right M ha hx G)).sub (h.direct_left M ha hx G)
  have hm := (((h.rank M ha hx).right (logSum a X M (vals G))).add
    ((h.logs M ha hx).right (rankSum a X M (vals G)))).div (tags M).card
  exact ((h.arch M a X G).add hp).add hm

end Expansion
end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.Expansion.linear
