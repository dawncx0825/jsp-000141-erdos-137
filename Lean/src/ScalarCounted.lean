import ScalarUniform
import ScalarLedger
import ScalarRank

/- A single run of the common graph records all pairwise signed
dot products of the auxiliary inputs minus those of the outputs. -/
namespace Erdos137.Scalar.Sink.Envelope
open Module Submodule Setting Finset
noncomputable section
variable {K S C J X : Type} [Field K] [DecidableEq J] [Fintype J]
  {P : Chart S C J X} {B : Setting K S J} (H : Envelope P B)
  (N Z : ℕ) (hz : ∀ c, 4*N*H.t c ≤ Z)

def phaseValue (h k : ℕ) : S → S → ℝ :=
  (∑ j, (prodCost (H.atTag N true j h k) - prodCost (H.atTag N true j h h))) +
  (∑ j, (prodCost (H.atTag N false j k k) - prodCost (H.atTag N false j h k)))

include hz in
theorem counted_phase (h k : ℕ) (hh : h ≤ k) (hk : k ≤ N)
    (A : Chain K (Space K N) (S × ℕ)) (hA : A.output = B.levels N h h)
    (v : S → S → ℝ)
    (hc : A.Ledger (B.levels N 0 0) (Supply P N Z) prodCost v) :
    ((H.phase N h k).foldl Chain.step A).Ledger (B.levels N 0 0) (Supply P N Z)
      prodCost (v + H.phaseValue N h k) := by
  have hinc : B.levels N h h ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_raise N (B.t x.1) (B.a x.1) h k hh) x.2
  have hdec : B.levels N k k ≤ B.levels N h k :=
    fun x => row_mono _ (clipped_lowering N (B.t x.1) (B.a x.1) h k hh) x.2
  have hi := batch_complete true (fun x : S × ℕ => B.tag x.1) (B.levels N h k)
    (H.full.floorLevel N h) A (by rw [hA]; exact hinc) (by rw [hA]; exact H.floor _ _ _)
  have hp := hc.batch true (fun x => B.tag x.1) (B.levels N h k) (H.full.floorLevel N h)
    Finset.univ.toList (Finset.nodup_toList _) (by rw [hA]; exact hinc)
    (by rw [hA]; exact H.floor _ _ _)
    (fun j => H.aux N Z hz true j h k hk)
    (by intro j; rw [hA]; exact H.aux N Z hz true j h h (hh.trans hk))
  have hq := hp.batch false (fun x => B.tag x.1) (B.levels N k k) (H.full.ceilLevel N k)
    Finset.univ.toList (Finset.nodup_toList _) (by rw [hi]; exact hdec)
    (by rw [hi]; exact H.ceil _ _ _)
    (fun j => H.aux N Z hz false j k k hk)
    (by intro j; rw [hi]; exact H.aux N Z hz false j h k hk)
  rw [hA,hi,sum_map_toList,sum_map_toList,add_assoc] at hq
  rw [phase,List.foldl_append]
  exact hq

include hz in
theorem counted (r w : ℕ) (h : r*w ≤ N) :
    ((H.schedule N w r).foldl Chain.step (Chain.start (B.levels N 0 0))).Ledger
      (B.levels N 0 0) (Supply P N Z) prodCost
        (∑ l ∈ range r, H.phaseValue N (l*w) ((l+1)*w)) := by
  induction r with
  | zero =>
    rw [sum_range_zero]
    exact Chain.ledger_start _ _ _
  | succ r ih =>
    rw [schedule,List.foldl_append,sum_range_succ]
    have hi := Nat.mul_le_mul_right w (Nat.le_succ r)
    exact H.counted_phase N Z hz _ _ hi h _ (H.schedule_output N w r) _ (ih (hi.trans h))

theorem phaseValue_eq (h w : ℕ) (s z : S) :
    H.phaseValue N h (h+w) s z =
      ∑ j, ∑ i, H.expense N j h (h+w) s z i := by
  simp only [phaseValue,Pi.add_apply,Finset.sum_apply,Pi.sub_apply,prodCost,
    H.atTag_ranks,expense,sum_add_distrib,sum_sub_distrib]

theorem counted_total (r w : ℕ) :
    (∑ l ∈ range r, H.phaseValue (r*w) (l*w) ((l+1)*w)) =
      (fun s z => H.cost s z r w) := by
  funext s z
  rw [cost,Finset.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun l hl => ?_
  have hk := Nat.mul_le_mul_right w (Nat.succ_le_of_lt (mem_range.mp hl))
  rw [Nat.succ_mul] at hk ⊢
  rw [phaseValue_eq,sum_comm (s:=range (r*w+1))]
  refine sum_congr rfl fun j _ => ?_
  rw [H.expense_sum _ _ _ _ s z hk]
  simp only [Nat.cast_mul,mul_assoc]

theorem paid (r w : ℕ) (Z : ℕ) (hZ : ∀ c, 4*(r*w)*H.t c ≤ Z) :
    (H.complete r w).Ledger (B.levels (r*w) 0 0) (Supply P (r*w) Z)
      prodCost (fun s z => H.cost s z r w) := by
  rw [← H.counted_total]
  exact H.counted (r*w) Z hZ r w le_rfl
end
end Erdos137.Scalar.Sink.Envelope
