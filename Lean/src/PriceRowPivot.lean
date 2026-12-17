import PriceColumnPeel
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Matrix Finset
open scoped Classical
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)
  {α : Type} [Fintype α] [DecidableEq α] (s : Jets.Slot p K)

def cutAxis (k : α) := diagonal (fun j => if j=k then P.eta s else 1)

theorem cutAxis_det (k : α) : (cutAxis P s k).det = P.eta s := by simp [cutAxis]

theorem row_pivot (R : Matrix α α P.R) (hr : P.ev s R.det ≠ 0) (i : α) :
    ∃ (k : α) (V : Matrix α α P.R), V.det = 1 ∧ P.ev s (R i k) ≠ 0 ∧
    ∀ l, P.ev s (R i l) = P.ev s (R i k) * P.ev s (V k l) := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => ‖P.ev s (R i j)‖) ⟨i,mem_univ i⟩
  have hn : P.ev s (R i k) ≠ 0 := by
    intro hz
    apply hr
    have h := congrArg (fun M : Matrix α α P.R => P.ev s (M i i)) (mul_adjugate R)
    simp only [mul_apply,map_sum,map_mul,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one] at h
    rw [← h]
    refine sum_eq_zero fun j _ => ?_
    have hj : P.ev s (R i j) = 0 :=
      norm_le_zero_iff.mp ((hk j (mem_univ j)).trans (by rw [hz,norm_zero]))
    rw [hj,zero_mul]
  let c (j) := if j=k then 1 else P.teich s.1 (P.ev s (R i j)/P.ev s (R i k))
  let V := ((1:Matrix α α P.R).updateCol k c)ᵀ
  have hv : V.det = 1 := by rw [det_transpose,det_single_col]; simp [c]
  refine ⟨k,V,hv,hn,fun l => ?_⟩
  have hl : V k l = c l := by simp [V]
  rw [hl]
  by_cases h : l = k
  · simp [h,c]
  rw [show c l = _ from ite_eq_right h,P.ev_teich _ _ _ (by
    rw [norm_div]; exact div_le_one_of_le₀ (hk l (mem_univ l)) (norm_nonneg _)),mul_div_cancel₀ _ hn]

omit [DecidableEq α] in
theorem row_mix (R V : Matrix α α P.R) (i k : α)
    (hv : ∀ l, P.ev s (R i l) = P.ev s (R i k) * P.ev s (V k l)) (M : Matrix α α P.R)
    (j : α) : P.ev s ((R*M) i j) = P.ev s (R i k) * P.ev s ((V*M) k j) := by
  simp only [mul_apply,map_sum,map_mul,mul_sum]
  exact sum_congr rfl fun l _ => by rw [hv l,mul_assoc]

theorem row_div (M : Matrix α α P.R) (i : α) (h : ∀ j, P.eta s ∣ M i j) :
    ∃ N : Matrix α α P.R, M = cutAxis P s i * N := by
  choose w hw using h
  refine ⟨M.updateRow i w,?_⟩
  ext k l
  by_cases hk : k=i
  · simp [cutAxis,hk,diagonal_mul,hw]
  simp [cutAxis,hk,diagonal_mul]

theorem row_step (R M : Matrix α α P.R) (i : α)
    (hr : P.ev s R.det ≠ 0) (hm : ∀ j, P.eta s ∣ (R*M) i j) :
    ∃ (k : α) (U S N : Matrix α α P.R),
      U.det = 1 ∧ P.ev s (R i k) ≠ 0 ∧
      (∀ j, P.ev s ((R*U) i j) = if j=k then P.ev s (R i k) else 0) ∧
      R * (U * cutAxis P s k) = cutAxis P s i * S ∧ M = U * cutAxis P s k * N ∧
      S.det = R.det := by
  obtain ⟨k,V,hv,hn,h⟩ := row_pivot P s R hr i
  let U := V.adjugate
  have h₁ : U*V = 1 := by simp [U,adjugate_mul,hv]
  have h₂ : V*U = 1 := by simp [U,mul_adjugate,hv]
  have hu : U.det = 1 := by simp [U,det_adjugate,hv]
  have h₃ (j) : P.ev s ((R*U) i j) = if j=k then P.ev s (R i k) else 0 := by
    rw [row_mix P s R V i k h U,h₂]
    by_cases he : j=k
    · subst j; rw [one_apply_eq,map_one,mul_one,ite_eq_left rfl]
    rw [one_apply_ne (Ne.symm he),map_zero,mul_zero,ite_eq_right he]
  obtain ⟨N,hN⟩ := row_div P s (V*M) k (fun j => (P.ker s _).mp
    ((mul_eq_zero.mp ((row_mix P s R V i k h M j).symm.trans ((P.ker s _).mpr (hm j)))).resolve_left hn))
  obtain ⟨S,hS⟩ := row_div P s (R*(U*cutAxis P s k)) i (fun j => by
    rw [← Matrix.mul_assoc,cutAxis,mul_diagonal,← P.ker,map_mul,h₃]
    by_cases hj : j=k
    · simp [hj,(P.ker s _).mpr (dvd_refl _)]
    simp [hj])
  refine ⟨k,U,S,N,hu,hn,h₃,hS,?_,?_⟩
  · rw [Matrix.mul_assoc,← hN,← Matrix.mul_assoc,h₁,Matrix.one_mul]
  have he := congrArg Matrix.det hS
  simp only [det_mul,hu,one_mul,cutAxis_det] at he
  exact (mul_cancel_left_mem_nonZeroDivisors (P.eta_regular s)).mp
    (he.symm.trans (mul_comm ..))
end
end Erdos137.Price
#print axioms Erdos137.Price.row_step
