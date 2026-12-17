import GeomEndpoint
import GeomMirror

noncomputable section
namespace Erdos137.Relative.Joint.Spacing.Lines.Classes
open Finset Matrix Real
open scoped Classical Matrix
variable {N : ℕ} {m : Fin N → ℝ} {D : Lines m} (C : D.Classes)
  {d : ℝ}

theorem endpoint_ratio (hd : 0 < d) {i j : Fin N} (h : j ∈ D.pairs i) :
    (C.endpoint hd).ratio i j = (D.forward d i j)⁻¹ ∧
    (C.endpoint hd).ratio j i = D.forward d j i := by
  have hw := D.moved_width d j
  have hv := D.moved_width d i
  rcases D.gap₄ hd h with ⟨h₁,h₂,h₃,h₄⟩
  change 1 + m j / (D.finish d i-D.finish d j) = _ ∧
    1 + m i / (D.finish d j-D.finish d i) = _
  simp only [forward,ite_eq_left h,ite_eq_right (D.one_way h),inv_div]
  rw [← neg_sub (D.finish d j) (D.finish d i),div_neg]
  constructor
  · field_simp
    linarith only [hw]
  · field_simp
    linarith only [hv]

theorem mirror_ratio (hd : 0 < d) {i j : Fin N} (h : j ∈ D.pairs i) :
    (C.endpoint hd).mirror.ratio i j = D.backward d i j ∧
    (C.endpoint hd).mirror.ratio j i = (D.backward d j i)⁻¹ := by
  have hw := D.moved_width d j
  have hv := D.moved_width d i
  rcases D.gap₄ hd h with ⟨h₁,h₂,h₃,h₄⟩
  have he (k : Fin N) : (C.endpoint hd).mirror.D.rank k = -D.start d k := by
    change m k - D.finish d k = _
    linarith only [D.moved_width d k]
  unfold Endpoint.ratio
  rw [he,he]
  simp only [backward,ite_eq_left h,ite_eq_right (D.one_way h),inv_div,neg_sub_neg]
  change 1 + m j / (D.start d j-D.start d i) = _ ∧
    1 + m i / (D.start d i-D.start d j) = _
  rw [← neg_sub (D.start d j) (D.start d i),div_neg]
  constructor
  · field_simp
    linarith only [hw]
  · field_simp
    linarith only [hv]

theorem forward_pivot (hd : 0 < d) (i : Fin N) :
    (C.endpoint hd).pivot i = D.F d i := by
  let s := univ.filter fun j => i ∈ D.pairs j
  have hdj : Disjoint (D.pairs i) s :=
    disjoint_left.mpr fun j h hj => D.one_way h (mem_filter.mp hj).2
  have h₁ : (∏ j ∈ s, (C.endpoint hd).ratio i j) =
      ∏ j ∈ s, D.forward d i j :=
    prod_congr rfl fun _ h => (C.endpoint_ratio hd (mem_filter.mp h).2).2
  have h₂ : (∏ j ∈ D.pairs i, (C.endpoint hd).ratio i j) =
      (∏ j ∈ D.pairs i, D.forward d i j)⁻¹ := by
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun _ h => (C.endpoint_ratio hd h).1
  rw [Endpoint.pivot,Endpoint.T_total,C.prev hd,C.later hd,h₁,h₂,F,neighbors,prod_union hdj]
  change m i * _ / _ = _
  rw [div_inv_eq_mul]
  ring

theorem backward_pivot (hd : 0 < d) (i : Fin N) :
    (C.endpoint hd).mirror.pivot i = D.F' d i := by
  let s := univ.filter fun j => i ∈ D.pairs j
  have hdj : Disjoint (D.pairs i) s :=
    disjoint_left.mpr fun j h hj => D.one_way h (mem_filter.mp hj).2
  have hf : (C.endpoint hd).mirror.D.later i = s := by
    ext j
    simp only [Endpoint.next_iff,C.later,s,mem_filter,mem_univ,true_and]
  have hb : (C.endpoint hd).mirror.D.rev.later i = D.pairs i := by
    ext j
    rw [OrderLine.earlier,Endpoint.next_iff,C.later]
  have h₁ : (∏ j ∈ s, (C.endpoint hd).mirror.ratio i j) =
      (∏ j ∈ s, D.backward d i j)⁻¹ := by
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun _ h => (C.mirror_ratio hd (mem_filter.mp h).2).2
  have h₂ : (∏ j ∈ D.pairs i, (C.endpoint hd).mirror.ratio i j) =
      ∏ j ∈ D.pairs i, D.backward d i j :=
    prod_congr rfl fun _ h => (C.mirror_ratio hd h).1
  rw [Endpoint.pivot,Endpoint.T_total,hb,hf,h₁,h₂,F',neighbors,prod_union hdj]
  change m i * _ / _ = _
  rw [div_inv_eq_mul]
  ring

theorem factors (hd : 0 < d) :
    let P := C.endpoint hd
    (P.factorᵀ * P.factor = P.mirror.factorᵀ * P.mirror.factor) ∧
    P.metric.trace ≤ 2 * ∑ i, D.F d i ∧
    P.metric *ᵥ (1 : Fin N → ℝ) = m ∧
    ∀ i, P.factor i i = √(D.F d i) ∧ P.mirror.factor i i = √(D.F' d i) := by
  refine ⟨(C.endpoint hd).common,?_,(C.endpoint hd).row_sum,fun i => ?_⟩
  · simpa only [C.forward_pivot hd] using (C.endpoint hd).trace_le
  · rw [Endpoint.factor_diag,Endpoint.factor_diag,C.forward_pivot hd,C.backward_pivot hd]
    exact ⟨rfl,rfl⟩

end Erdos137.Relative.Joint.Spacing.Lines.Classes
#print axioms Erdos137.Relative.Joint.Spacing.Lines.Classes.factors

