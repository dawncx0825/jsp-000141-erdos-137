import GeomSpacing

/- Elementary left and right eigenrows for the rank-one endpoint
   perturbation of S A.6. Each block may be independently ordered.
   Products of ratios replace spectral projections. -/
noncomputable section
namespace Erdos137.Relative.Joint
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

omit [Fintype I] in
private theorem product_change (s : Finset I) (a f : I → ℝ)
    (ha : ∀ i ∈ s, ∀ j ∈ s, a i = a j → i = j) :
    1 + (∑ i ∈ s, (f i-1) * ∏ j ∈ s.filter (fun j => a j < a i), f j) = ∏ i ∈ s, f i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image a hs
    have he : s.filter (fun j => a j < a i) = s.erase i := by
      ext j
      rw [mem_filter,mem_erase]
      exact ⟨fun h => ⟨fun e => h.2.ne (congrArg a e),h.1⟩,fun h => ⟨h.2,
        (hmax j h.2).lt_of_ne (fun e => h.1 (ha j h.2 i hi e))⟩⟩
    have hj (j) (h : j ∈ s.erase i) :
        s.filter (fun k => a k < a j) = (s.erase i).filter (fun k => a k < a j) := by
      ext k
      simp only [mem_filter,mem_erase]
      exact ⟨fun v => ⟨⟨fun e => (v.2.trans_le (hmax j (mem_erase.mp h).2)).ne
        (congrArg a e),v.1⟩,v.2⟩,fun v => ⟨v.1.2,v.2⟩⟩
    have step := ih (s.erase i) (erase_ssubset hi) fun k hk l hl =>
      ha k (mem_erase.mp hk).2 l (mem_erase.mp hl).2
    rw [← add_sum_erase _ _ hi,he,← mul_prod_erase _ _ hi]
    rw [sum_congr (rfl : s.erase i = s.erase i) fun j h =>
      congrArg ((f j-1) * ·) (congrArg (fun t : Finset I => ∏ k ∈ t, f k) (hj j h))]
    linarith only [step]

structure OrderLine (I : Type) where
  block : I → I → Prop
  equiv : Equivalence block
  rank : I → ℝ
  inj : ∀ i j, block i j → rank i = rank j → i = j

namespace OrderLine
variable (D : OrderLine I)

def rev : OrderLine I where
  block := D.block
  equiv := D.equiv
  rank i := -D.rank i
  inj i j h e := D.inj i j h (neg_injective e)

def later (i : I) := univ.filter fun j => D.block i j ∧ D.rank i < D.rank j

theorem mem {i j : I} :
    j ∈ D.later i ↔ D.block i j ∧ D.rank i < D.rank j := by simp [later]

theorem earlier {i j : I} : j ∈ D.rev.later i ↔ i ∈ D.later j := by
  simp only [mem,rev,neg_lt_neg_iff]
  exact and_congr ⟨D.equiv.symm,D.equiv.symm⟩ Iff.rfl

theorem trans {i j k : I} (h : j ∈ D.later i) (g : k ∈ D.later j) :
    k ∈ D.later i := D.mem.mpr ⟨D.equiv.trans (D.mem.mp h).1 (D.mem.mp g).1,
      (D.mem.mp h).2.trans (D.mem.mp g).2⟩

theorem irrefl (i : I) : i ∉ D.later i := fun h => lt_irrefl _ (D.mem.mp h).2

variable (f : I → I → ℝ)

def tailAt (i j : I) := (D.later i).filter (fun k => D.rank k < D.rank j)
def piece (i j : I) := (f i j-1) * ∏ k ∈ D.tailAt i j, f i k

def row (i j : I) :=
  (if i = j then (1:ℝ) else 0) + if j ∈ D.later i then D.piece f i j else 0

theorem diagonal (i : I) : D.row f i i = 1 := by simp [row,D.irrefl i]

theorem support {i j : I} (h : D.row f i j ≠ 0) : i = j ∨ j ∈ D.later i := by
  by_contra! hn
  exact h (by simp [row,hn.1,hn.2])

theorem after {i j : I} (h : j ∈ D.later i) : D.row f i j = D.piece f i j := by
  have hn : i ≠ j := fun e => D.irrefl i (e ▸ h)
  simp [row,h,hn]

theorem later_inj (i : I) :
    ∀ j ∈ D.later i, ∀ k ∈ D.later i, D.rank j = D.rank k → j = k :=
  fun j hj k hk => D.inj j k
    (D.equiv.trans (D.equiv.symm (D.mem.mp hj).1) (D.mem.mp hk).1)

theorem total (i : I) : (∑ j, D.row f i j) = ∏ j ∈ D.later i, f i j := by
  have ht := product_change (D.later i) D.rank (f i) (D.later_inj i)
  simpa [row,sum_add_distrib,← sum_filter,later,piece,tailAt] using ht

theorem partial_total {i j : I} (h : j ∈ D.later i) :
    (∑ k ∈ D.rev.later j, D.row f i k) = ∏ k ∈ D.tailAt i j, f i k := by
  have ht := product_change (D.tailAt i j) D.rank (f i) fun a ha b hb =>
    D.later_inj i a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  have he : (D.rev.later j).filter (fun k => k ∈ D.later i) = D.tailAt i j := by
    ext k
    simp only [tailAt,mem_filter,D.earlier,D.mem]
    constructor
    · exact fun h' => ⟨h'.2,h'.1.2⟩
    · exact fun h' => ⟨⟨D.equiv.trans (D.equiv.symm h'.1.1)
        (D.mem.mp h).1,h'.2⟩,h'.1⟩
  have he' (k) (hk : k ∈ D.tailAt i j) :
      (D.tailAt i j).filter (fun a => D.rank a < D.rank k) = D.tailAt i k := by
    ext a
    simp only [tailAt,mem_filter]
    exact ⟨fun v => ⟨v.1.1,v.2⟩,fun v =>
      ⟨⟨v.1,v.2.trans (mem_filter.mp hk).2⟩,v.2⟩⟩
  rw [← ht]
  unfold row
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (D.earlier.mpr h),← sum_filter,he]
  refine congrArg (1 + ·) (sum_congr rfl fun k hk => ?_)
  rw [piece,he' k hk]

theorem recurrence (i j : I) :
    D.row f i j = (if i = j then (1:ℝ) else 0) +
      (f i j-1) * (∑ k ∈ D.rev.later j, D.row f i k) := by
  by_cases h : j ∈ D.later i
  · rw [D.partial_total f h]
    simp [row,h,piece]
  have he : (∑ k ∈ D.rev.later j, D.row f i k) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    by_contra hn
    rcases D.support f hn with e|e
    · subst k; exact h (D.earlier.mp hk)
    · exact h (D.trans e (D.earlier.mp hk))
  rw [he]
  simp [row,h]

end OrderLine
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.OrderLine.total
#print axioms Erdos137.Relative.Joint.OrderLine.recurrence
