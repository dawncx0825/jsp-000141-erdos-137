import GeomPivots
import GeomResidue

/- From the field labels to blockwise endpoint operators. Classes
   consist of one label or one pair of conjugate labels. -/
noncomputable section
namespace Erdos137.Relative.Joint
open Finset
open scoped Classical BigOperators ComplexConjugate

namespace Spacing.Lines
variable {N : ℕ} {m : Fin N → ℝ} (D : Lines m)

structure Classes where
  block : Fin N → Fin N → Prop
  equiv : Equivalence block
  cover : ∀ ⦃i j⦄, block i j → i ≠ j → j ∈ D.pairs i ∨ i ∈ D.pairs j
  pair : ∀ ⦃i j⦄, j ∈ D.pairs i → block i j

namespace Classes
variable {D} (C : D.Classes) {d : ℝ} (hd : 0 < d)

def order (hd : 0 < d) : OrderLine (Fin N) where
  block := C.block
  equiv := C.equiv
  rank := D.finish d
  inj i j h e := by
    by_contra hn
    rcases C.cover h hn with p|p
    · exact (sub_pos.mp (D.gap₄ hd p).2.2.1).ne e
    · exact (sub_pos.mp (D.gap₄ hd p).2.2.1).ne e.symm

theorem later_eq (hd : 0 < d) (i : Fin N) : (C.order hd).later i = D.pairs i := by
  ext j
  rw [OrderLine.mem]
  change C.block i j ∧ D.finish d i < D.finish d j ↔ _
  refine ⟨fun h => ?_,fun h => ⟨C.pair h,sub_pos.mp (D.gap₄ hd h).2.2.1⟩⟩
  rcases C.cover h.1 (fun e => h.2.ne (congrArg _ e)) with p|p
  · exact p
  · exact (h.2.asymm (sub_pos.mp (D.gap₄ hd p).2.2.1)).elim

def endpoint (hd : 0 < d) : Endpoint (Fin N) where
  D := C.order hd
  m := m
  pos := D.positive
  sep i j h := by
    rw [C.later_eq hd] at h
    change D.finish d i < D.finish d j - m j
    linarith only [(D.gap₄ hd h).1, D.moved_width d j]

theorem later (hd : 0 < d) (i : Fin N) : (C.endpoint hd).D.later i = D.pairs i :=
  C.later_eq hd i

theorem prev (hd : 0 < d) (i : Fin N) :
    (C.endpoint hd).D.rev.later i = univ.filter fun j => i ∈ D.pairs j := by
  ext j
  rw [OrderLine.earlier,C.later hd,mem_filter]
  simp

end Classes
end Spacing.Lines

namespace Pieces
variable {E : Type} [Field E] [NumberField E] (J : Pieces E) (σ : E →+* ℂ)

theorem equivalence : Equivalence (J.related σ) where
  refl _ := Or.inl rfl
  symm := J.flip σ
  trans := by
    intro i j k hij hjk
    rcases hij with h|h <;> rcases hjk with g|g
    · exact Or.inl (h.trans g)
    · exact Or.inr (by rw [h]; exact g)
    · exact Or.inr (by rw [← g]; exact h)
    · left
      ext x
      apply σ.injective
      rw [h x,g x]
      simp

variable {κ : ℝ}

theorem same_ordered {i j : Fin J.N} (h : J.label i = J.label j)
    (hd : J.p κ i ≤ J.q κ j) :
    J.rightEnd κ σ i ≤ J.leftEnd κ σ j ∨ J.rightEnd κ σ j ≤ J.leftEnd κ σ i := by
  have he : J.positive σ i ↔ J.positive σ j := by unfold positive; rw [h]
  by_cases hs : J.positive σ j <;> simp [leftEnd,rightEnd,he,hs,hd]

theorem covered (hk : 0 < κ) {i j : Fin J.N} (h : J.related σ i j) (hn : i ≠ j) :
    J.rightEnd κ σ i ≤ J.leftEnd κ σ j ∨ J.rightEnd κ σ j ≤ J.leftEnd κ σ i := by
  by_cases he : J.label i = J.label j
  · have ha : (J.band i).hi ≤ (J.band j).lo ∨ (J.band j).hi ≤ (J.band i).lo := by
      rcases lt_or_gt_of_ne hn with h'|h'
      · exact J.apart _ _ h' he
      · exact (J.apart _ _ h' he.symm).symm
    rcases ha with h'|h'
    · exact (J.same_ordered σ he.symm (div_le_div_of_nonneg_left hk.le (J.band i).hi_pos h')).symm
    · exact J.same_ordered σ he (div_le_div_of_nonneg_left hk.le (J.band j).hi_pos h')
  have ho := J.opposite σ he (h.resolve_left he)
  have hi : 0 < J.q κ i := div_pos hk (J.band i).hi_pos
  have hj : 0 < J.q κ j := div_pos hk (J.band j).hi_pos
  by_cases hs : J.positive σ j
  · left
    simp [leftEnd,rightEnd,ho,hs]
    linarith
  · right
    simp [leftEnd,rightEnd,ho,hs]
    linarith

def classes (hk : 0 < κ) : (J.lines σ hk).Classes where
  block := J.related σ
  equiv := J.equivalence σ
  cover := by
    intro i j h hn
    rcases J.covered σ hk h hn with a|a
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h,a⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,J.flip σ h,a⟩)
  pair := fun _ _ h => (mem_filter.mp h).2.1

end Pieces
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Spacing.Lines.Classes.endpoint
#print axioms Erdos137.Relative.Joint.Pieces.classes
