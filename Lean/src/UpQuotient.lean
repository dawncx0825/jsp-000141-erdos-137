import ScalarPrefixFlag
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace Erdos137.Up
open Erdos137.Scalar.Frame Erdos137.Relative Matrix Real Finset
open scoped Classical
noncomputable section

variable {M V : Type} [Fintype M] [DecidableEq M] {h k : ℕ}
  (B : Matrix (Fin h) M ℂ) (R : Matrix (Fin k) M ℂ)

def stack : Matrix (Fin (h+k)) M ℂ :=
  (fromRows B R).submatrix finSumFinEquiv.symm id

theorem stack_det (Q : Matrix M M ℂ) (hc : R*Q⁻¹*Bᴴ = 0) :
    (stack B R * Q⁻¹ * (stack B R)ᴴ).det =
      (B*Q⁻¹*Bᴴ).det * (R*Q⁻¹*Rᴴ).det := by
  let W := fromRows B R
  have he : W * Q⁻¹ * Wᴴ = fromBlocks (B*Q⁻¹*Bᴴ) (B*Q⁻¹*Rᴴ)
      (R*Q⁻¹*Bᴴ) (R*Q⁻¹*Rᴴ) := by
    ext i j
    cases i <;> cases j <;> rfl
  have hm : stack B R * Q⁻¹ * (stack B R)ᴴ =
      (W * Q⁻¹ * Wᴴ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    rfl
  rw [hm,det_submatrix_equiv_self,he,hc,det_fromBlocks_zero₂₁]

variable (s : PrefixSum V M)

def quotientTerms : PrefixSum V M :=
  bundle (T:=Fin s.count × Bool) (fun i => s.point i.1)
    (fun i => if i.2 then s.coeff i.1 else -s.coeff i.1)
    (fun i => if i.2 then h + s.len i.1 else h)
    (fun i => match i with
      | (j,true) => stack B (s.row j)
      | (_,false) => B)

theorem after_degree : (quotientTerms B s).degree = s.degree := by
  rw [quotientTerms,bundle_degree,Fintype.sum_prod_type,PrefixSum.degree]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,Nat.cast_add]
  ring

theorem after_eval (Q : V → Matrix M M ℂ) :
    (quotientTerms B s).eval Q =
      ∑ i, s.coeff i * (prefixLog (stack B (s.row i)) (Q (s.point i)) -
        prefixLog B (Q (s.point i))) := by
  rw [quotientTerms,bundle_eval,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [ite_true,Bool.false_eq_true,ite_false,neg_mul,mul_add,mul_neg,sub_eq_add_neg]

theorem after_orthogonal (Q : V → Matrix M M ℂ) (hs : s.Good Q)
    (hb : ∀ v, (B*(Q v)⁻¹*Bᴴ).det ≠ 0)
    (hc : ∀ i, s.row i*(Q (s.point i))⁻¹*Bᴴ = 0) :
    (quotientTerms B s).Good Q ∧ (quotientTerms B s).eval Q = s.eval Q := by
  constructor
  · apply bundle_good
    rintro ⟨i,b⟩
    cases b
    · exact hb _
    · exact ne_of_eq_of_ne (stack_det B (s.row i) _ (hc i)) (mul_ne_zero (hb _) (hs i))
  rw [after_eval,PrefixSum.eval]
  refine sum_congr rfl fun i _ => congrArg (s.coeff i * ·) ?_
  rw [prefixLog,prefixLog,prefixLog,stack_det B _ _ (hc i),norm_mul,
    log_mul (norm_ne_zero_iff.mpr (hb _)) (norm_ne_zero_iff.mpr (hs i))]
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.after_orthogonal
