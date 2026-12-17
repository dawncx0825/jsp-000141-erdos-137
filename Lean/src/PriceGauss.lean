import PriceFlag
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Finset Matrix
open scoped Classical
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)
  (s : Jets.Slot p K) {n : ℕ}

def detEval (M : Matrix (Fin n) (Fin n) P.R) := P.ev s M.det

theorem gauss (M : Matrix (Fin (n+1)) (Fin (n+1)) P.R) (hm : detEval P s M ≠ 0) :
    ∃ (k : Fin (n+1)) (c : Fin (n+1) → P.R),
    let X := Matrix.of (fun i j => M i j + c i * M k j)
    let N := X.submatrix k.succAbove Fin.succ
    P.ev s (M k 0) ≠ 0 ∧ detEval P s N ≠ 0 ∧
    (∀ i, P.ev s (X (k.succAbove i) 0) = 0) ∧
    Scalar.price (detEval P s M) = Scalar.price (detEval P s N) + Scalar.price (P.ev s (M k 0)) := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => ‖P.ev s (M i 0)‖) univ_nonempty
  have ha : P.ev s (M k 0) ≠ 0 := by
    intro hz
    apply hm
    rw [detEval,Matrix.det_succ_column_zero,map_sum]
    refine sum_eq_zero fun i _ => ?_
    have hi : P.ev s (M i 0) = 0 := norm_le_zero_iff.mp
      ((hk i (mem_univ i)).trans (by rw [hz,norm_zero]))
    rw [map_mul,map_mul,hi,mul_zero,zero_mul]
  let c (i) := if i = k then (0 : P.R) else P.teich s.1 (-P.ev s (M i 0) / P.ev s (M k 0))
  let X := Matrix.of (fun i j => M i j + c i * M k j)
  let N := X.submatrix k.succAbove Fin.succ
  have ck : c k = 0 := ite_eq_left rfl
  have hx : X.det = M.det := det_eq_of_forall_row_eq_smul_add_const c k ck (fun _ _ => rfl)
  have hi (i) (h : i ≠ k) : P.ev s (X i 0) = 0 := by
    have hh : ‖-P.ev s (M i 0) / P.ev s (M k 0)‖ ≤ 1 := by
      rw [norm_div,norm_neg]
      exact div_le_one_of_le₀ (hk i (mem_univ i)) (norm_nonneg _)
    unfold X c
    rw [of_apply,ite_eq_right h,map_add,map_mul,P.ev_teich _ _ _ hh,div_mul_cancel₀ _ ha,add_neg_cancel]
  have he : detEval P s M = (-1:ℂ_[p]) ^ k.val * P.ev s (M k 0) * detEval P s N := by
    rw [detEval,← hx,det_succ_column_zero,map_sum,sum_eq_single k]
    · have h : X k 0 = M k 0 := by simp [X,ck]
      rw [map_mul,map_mul,h,map_pow,map_neg,map_one]
      rfl
    · intro i _ h
      rw [map_mul,map_mul,hi i h,mul_zero,zero_mul]
    · simp
  have hn : detEval P s N ≠ 0 := fun e => hm (he.trans (by rw [e,mul_zero]))
  refine ⟨k,c,ha,hn,fun i => hi _ (Fin.succAbove_ne k i),?_⟩
  rw [he,Scalar.price_mul (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha) hn,
    Scalar.price_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ha,Scalar.price_pow,
    show Scalar.price (-1:ℂ_[p]) = 0 by simp [Scalar.price],mul_zero,zero_add,add_comm]

end
end Erdos137.Price
#print axioms Erdos137.Price.gauss
