import UpTensorJet
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame.Polar Finset NumberField Module Submodule
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  (M : Matrix (Fin n) (Fin n) (𝓞 K)) (q : Fin n → ℕ)

theorem selector_rank (k : ℕ) :
    finrank K (fieldSpan (selectors K q k)) = Fintype.card {a // k ≤ q a} := by
  let f := fun i : {a // k ≤ q a} => (Pi.basisFun K (Fin n)) i.val
  have he : fieldSpan (selectors K q k) = span K (Set.range f) := by
    unfold fieldSpan selectors
    rw [← Set.range_comp]
    congr 2
    ext i j
    by_cases h : j = i.val <;> simp [f,Erdos137.Scalar.Frame.Clear.liftRows,h]
  rw [he]
  exact finrank_span_eq_card ((Pi.basisFun K (Fin n)).linearIndependent.comp
    Subtype.val Subtype.val_injective)

theorem pivot_total (hM : IsUnit M) (N : ℕ) (hq : ∀ i, q i ≤ N) :
    ∑ j, pivotSum M (selectors K q) N j = ∑ a, (q a:ℝ) := by
  obtain ⟨T,hT⟩ := chart M hM (Equiv.refl _)
  have hfull : fieldSpan (initial M n) = ⊤ := by
    rw [← image_head T M hT,head_n,Submodule.map_top,LinearMap.range_eq_top.mpr T.surjective]
  have hzero : fieldSpan (initial M 0) = ⊥ := by
    have hz : initial M 0 = ∅ := by
      ext x
      exact ⟨fun ⟨i,h,_⟩ => (Nat.not_lt_zero _ h).elim, fun h => h.elim⟩
    rw [hz, fieldSpan, Set.image_empty, span_empty]
  unfold pivotSum
  rw [sum_comm]
  trans ∑ k ∈ range N, ∑ a, if k < q a then (1:ℝ) else 0
  · refine sum_congr rfl fun k _ => ?_
    let f := fun r => (finrank K (↥(fieldSpan (selectors K q (k+1)) ⊓ fieldSpan (initial M r))):ℝ)
    rw [Fin.sum_univ_eq_sum_range (fun r => f (r+1)-f r),sum_range_sub]
    unfold f
    erw [hfull,hzero,inf_top_eq,inf_bot_eq,finrank_bot,Nat.cast_zero,sub_zero,selector_rank]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [Fintype.card_subtype]
    rfl
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,show (range N).filter (fun k => k < q a) = range (q a) by
    ext k; simp [and_iff_right_of_imp (fun h => lt_of_lt_of_le h (hq a))]]
  simp

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.pivot_total


