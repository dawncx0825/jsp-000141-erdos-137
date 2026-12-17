import PriceKernel

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Erdos137.Relative.Joint
open scoped Classical ComplexConjugate BigOperators
noncomputable section

theorem double_sum {n : ℕ} {f : Fin n → Fin n → ℝ} (h : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + 2 * ∑ i, ∑ j ∈ Ioi i, f i j := by
  let w (i j : Fin n) := if i < j then f i j else 0
  have he (i j : Fin n) : f i j =
      (if i = j then f i i else 0) + w i j + w j i := by
    rcases lt_trichotomy i j with ht|rfl|ht
    · simp [w,ht,ht.ne,not_lt.mpr ht.le]
    · simp [w]
    · simp [w,ht,ht.ne',not_lt.mpr ht.le,h j i]
  have hw (i : Fin n) : (∑ j, w i j) = ∑ j ∈ Ioi i, f i j := by
    unfold w
    rw [← sum_filter]
    congr 1
    ext j
    simp
  trans ∑ i, ∑ j, ((if i = j then f i i else 0) + w i j + w j i)
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
  simp only [sum_add_distrib,Fintype.sum_ite_eq]
  rw [show (∑ i, ∑ j, w j i) = ∑ j, ∑ i, w j i from sum_comm]
  simp_rw [hw]
  ring

variable {E : Type} [Field E] [NumberField E] (J : Pieces E) {κ : ℝ}

theorem raw_price (hk : 0 < κ) {σ : E →+* ℂ} (hs : ∃ x, σ x ≠ conj (σ x)) :
    (∑ i, ∑ j, entry J κ σ i j) =
      ((∑ i, J.diag κ i) - ∑ i, ∑ j ∈ Ioi i, J.crossed κ σ i j) - archConstant * J.width κ := by
  rw [double_sum (entry_comm J κ σ)]
  simp_rw [entry_diag J κ hk hs]
  have he (i : Fin J.N) :
      ∑ j ∈ Ioi i, entry J κ σ i j = -(∑ j ∈ Ioi i, J.crossed κ σ i j)/2 := by
    rw [← sum_neg_distrib,sum_div]
    exact sum_congr rfl fun j hj => entry_cross J κ hk hs (mem_Ioi.mp hj)
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← sum_div,sum_neg_distrib,Pieces.width]
  ring

theorem pieces_price (hk : 0 < κ) (hs : ∀ σ : E →+* ℂ, ∃ x, σ x ≠ conj (σ x)) :
    (𝔼 σ : E →+* ℂ, ∑ i, ∑ j, entry J κ σ i j) / 2 =
      J.arch κ - archConstant * J.width κ / 2 := by
  have h (σ : E →+* ℂ) := raw_price J hk (hs σ)
  simp_rw [h]
  rw [Pieces.arch,expect_sub_distrib,expect_const univ_nonempty,sub_div]
  congr 1
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← sum_div]
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.pieces_price
