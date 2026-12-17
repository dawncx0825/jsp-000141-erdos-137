import ShiftBilin
import GeomGroups

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Erdos137.Relative.Joint Erdos137.Trace
open scoped Classical ComplexConjugate
noncomputable section

def rect (K : ℝ → ℝ → ℝ) (l r u v : ℝ) :=
  K r v - K l v - (K r u - K l u)

def archConstant := log (2*π*exp 1)

theorem archConstant_eq : archConstant = log (2*π) + 1 := by
  rw [archConstant,Real.log_mul (by positivity) (by positivity),Real.log_exp]

theorem same_rect (l r u v : ℝ) : rect sameEnd l r u v = rect sameEnd u v l r := by
  have h (x y : ℝ) : sameEnd x y = sameEnd y x := by
    unfold sameEnd
    rw [min_comm,abs_sub_comm]
    ring
  rw [rect,rect,h r v,h l v,h r u,h l u]
  ring

theorem opp_rect (l r u v : ℝ) : rect oppEnd l r u v = -plusCost l r u v / 2 := by
  unfold rect oppEnd plusCost
  ring

theorem opp_rect_comm (l r u v : ℝ) : rect oppEnd l r u v = rect oppEnd u v l r := by
  have h (x y : ℝ) : oppEnd x y = oppEnd y x := by unfold oppEnd; rw [add_comm,add_comm x]
  rw [rect,rect,h r v,h l v,h r u,h l u]
  ring

theorem rect_step (l r u v : ℝ) :
    rect sameEnd l r u v + rect oppEnd l r u v = 2*stepCost l r u v := by
  unfold rect stepCost
  linear_combination split_endpoint r v - split_endpoint l v -
    split_endpoint r u + split_endpoint l u

theorem same_disjoint {l r u v : ℝ} (hl : l ≤ r) (hr : r ≤ u) (hu : u ≤ v) :
    rect sameEnd l r u v = -gapCost l r u v/2 := by
  have h := rect_step l r u v
  rw [opp_rect,disjointCost hl hr hu] at h
  linarith

theorem same_diag {l r : ℝ} (h : l ≤ r) :
    rect sameEnd l r l r =
    (1-eulerMascheroniConstant)*(r-l)+logPart r-logPart l-logPart (r-l) -
      archConstant*(r-l) := by
  have he := rect_step l r l r
  rw [opp_rect,diagonalCost h,gammaZero] at he
  rw [archConstant_eq]
  linarith

variable {E : Type} [Field E] [NumberField E] (J : Pieces E) (κ : ℝ)

/-- A real matrix on the actual labelled intervals. Its second summand is
only present for conjugate labels, at the specified embedding. -/
def entry (σ : E →+* ℂ) (i j : Fin J.N) :=
  (if J.label i = J.label j then
    rect sameEnd (J.q κ i) (J.p κ i) (J.q κ j) (J.p κ j) else 0) +
  (if ∀ x, σ (J.label i x) = conj (σ (J.label j x)) then
    rect oppEnd (J.q κ i) (J.p κ i) (J.q κ j) (J.p κ j) else 0)

theorem entry_comm (σ : E →+* ℂ) (i j : Fin J.N) : entry J κ σ i j = entry J κ σ j i := by
  have he : (∀ x, σ (J.label i x) = conj (σ (J.label j x))) ↔
      ∀ x, σ (J.label j x) = conj (σ (J.label i x)) := by
    constructor <;> intro h x <;> rw [h,starRingEnd_self_apply]
  simp only [entry,eq_comm (a:=J.label i),he,same_rect (J.q κ i) (J.p κ i) (J.q κ j),
    opp_rect_comm (J.q κ i) (J.p κ i) (J.q κ j)]

theorem ordered (hk : 0 < κ) (i : Fin J.N) : J.q κ i ≤ J.p κ i :=
  div_le_div_of_nonneg_left hk.le (J.band i).pos (J.band i).lt.le

theorem entry_diag (hk : 0 < κ) {σ : E →+* ℂ} (hs : ∃ x, σ x ≠ conj (σ x))
    (i : Fin J.N) :
    entry J κ σ i i = J.diag κ i - archConstant*J.m κ i := by
  obtain ⟨x,hx⟩ := hs
  have hn : ¬ ∀ y, σ (J.label i y) = conj (σ (J.label i y)) := by
    intro h
    obtain ⟨y,hy⟩ := (J.label i).surjective x
    exact hx (by simpa only [hy] using h y)
  simp only [entry,ite_true,ite_eq_right hn,add_zero,same_diag (ordered J κ hk i)]
  rfl

theorem entry_cross (hk : 0 < κ) {σ : E →+* ℂ} (hs : ∃ x, σ x ≠ conj (σ x))
    {i j : Fin J.N} (hij : i < j) :
    entry J κ σ i j = -J.crossed κ σ i j/2 := by
  by_cases he : J.label i = J.label j
  · obtain ⟨x,hx⟩ := hs
    have hn : ¬ ∀ y, σ (J.label i y) = conj (σ (J.label j y)) := by
      intro h
      obtain ⟨y,hy⟩ := (J.label j).surjective x
      exact hx (by simpa only [he,hy] using h y)
    rw [entry,Pieces.crossed,ite_eq_left he,ite_eq_left he,ite_eq_right hn,add_zero]
    split
    next h => exact same_disjoint (ordered J κ hk i) h (ordered J κ hk j)
    next h =>
      rcases J.apart i j hij he with h1|h1
      · rw [same_rect]
        exact same_disjoint (ordered J κ hk j)
          (div_le_div_of_nonneg_left hk.le ((J.band i).pos.trans (J.band i).lt) h1)
          (ordered J κ hk i)
      · exact False.elim (h (div_le_div_of_nonneg_left hk.le
          ((J.band j).pos.trans (J.band j).lt) h1))
  · simp only [entry,Pieces.crossed,ite_eq_right he,zero_add,opp_rect]
    split <;> simp

end
end Erdos137.Price
#print axioms Erdos137.Price.entry_cross
