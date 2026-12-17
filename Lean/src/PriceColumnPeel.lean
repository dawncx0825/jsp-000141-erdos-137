import PriceGauss
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Matrix Finset
open scoped Classical
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)
  {α : Type} [Fintype α] [DecidableEq α] (s : Jets.Slot p K)

theorem column_kernel (M : Matrix α α P.R) (h : P.ev s M.det = 0) :
    ∃ (k : α) (c : α → P.R), c k = 1 ∧ ∀ i, P.eta s ∣ (M *ᵥ c) i := by
  rw [RingHom.map_det] at h
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => ‖v j‖) ⟨i,mem_univ i⟩
  have hn : v k ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hi).trans_le (hk i (mem_univ i)))
  let c (j) := if j = k then (1:P.R) else P.teich s.1 (v j / v k)
  have hc (j) : P.ev s (c j) = v j / v k := by
    by_cases hj : j = k
    · subst j
      simp [c,hn]
    rw [show c j = _ from ite_eq_right hj,P.ev_teich _ _ _ (by
      rw [norm_div]; exact div_le_one_of_le₀ (hk j (mem_univ j)) (norm_nonneg _))]
  refine ⟨k,c,ite_eq_left rfl,fun j => ?_⟩
  rw [← P.ker,mulVec,dotProduct,map_sum]
  have hj := congrFun he j
  simp only [mulVec,dotProduct,Pi.zero_apply,RingHom.mapMatrix_apply,Matrix.map_apply] at hj
  simp only [map_mul,hc,← mul_div_assoc,← sum_div,hj,zero_div]

theorem det_single_col {R : Type} [CommRing R] (k : α) (c : α → R) :
    ((1:Matrix α α R).updateCol k c).det = c k := by
  have h := det_updateCol_sum (1:Matrix α α R) k c
  simp only [smul_eq_mul,det_one,mul_one,Matrix.one_apply,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,ite_true] at h
  exact h

theorem column_peel (M : Matrix α α P.R) (a : P.R) (h : M.det = P.eta s * a) :
    ∃ (k : α) (U N : Matrix α α P.R), U.det = 1 ∧ N.det = a ∧
      M*U = N*diagonal (fun j => if j = k then P.eta s else 1) := by
  obtain ⟨k,c,hc,hk⟩ := column_kernel P s M (by rw [h,map_mul,(P.ker s _).mpr (dvd_refl _),zero_mul])
  choose w hw using hk
  let U := (1:Matrix α α P.R).updateCol k c
  let N := M.updateCol k w
  have hu : U.det = 1 := (det_single_col k c).trans hc
  have he : M*U = N*diagonal (fun j => if j = k then P.eta s else 1) := by
    unfold U N
    rw [mul_updateCol,Matrix.mul_one]
    ext i j
    by_cases hj : j=k
    · subst j
      simp [mul_diagonal,hw,mul_comm]
    simp [mul_diagonal,hj]
  refine ⟨k,U,N,hu,?_,he⟩
  have hd := congrArg Matrix.det he
  rw [det_mul,det_mul,h,hu,mul_one,det_diagonal,prod_ite_eq',ite_eq_left (mem_univ k),mul_comm N.det] at hd
  exact (mul_cancel_left_mem_nonZeroDivisors (P.eta_regular s)).mp hd.symm

end
end Erdos137.Price
#print axioms Erdos137.Price.column_peel
