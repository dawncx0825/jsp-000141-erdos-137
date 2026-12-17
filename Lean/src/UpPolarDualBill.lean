import UpOrthoUniform
import UpPolarTotals
import UpTensorLengths
namespace Erdos137.Calibration
open Finset NumberField Matrix
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  (M R : Matrix (Fin n) (Fin n) (𝓞 K)) (S : (K →+* ℂ) → Fin n → ℝ)
  (Q : Fin n → ℕ) (B : ℝ)

def rowRate (j : Fin n) :=
  B + ∑ σ, gamma (m:=fun _ : Unit => n) (fun _ => M) (fun τ _ => S τ) σ () j

theorem rowRate_eq (j : Fin n) :
    rowRate M S B j = B + ∑ σ, Real.log (lengthRow (stdFrame M σ (S σ)) j) := by
  simp only [rowRate,lengthRow,Real.log_exp]
  rfl

def opposite (h : Fin n → ℝ) (H : ℝ) : Fin (n+n) → ℝ :=
  fun i => Sum.elim (fun j => H-h j) (fun _ => 0) ((dualOrder n).symm i)

theorem dual_bill (h : Fin n → ℝ) {H δ : ℝ} (hh : ∀ i, h i ∈ Set.Icc 0 H) (hd : 0 ≤ δ)
    (hγ : ∀ σ i, Real.log (lengthRow (stdFrame (dual R M) σ (doubled (S σ))) (dualOrder n (.inl i))) ≤
      Real.log (lengthRow (stdFrame M σ (S σ)) i) + Real.log (Q i) + δ)
    (J : Fin (n+n) → ℝ) (hj : ∀ i, 0 ≤ J i) :
    mainBill (opposite h H) (rowRate (dual R M) (fun σ => doubled (S σ)) B) J ≤
      rearBill H h (rowRate M S B) (fun i => Module.finrank ℚ K * Real.log (Q i)) +
        n*(H*(Module.finrank ℚ K*δ)) := by
  unfold mainBill rearBill
  rw [← Equiv.sum_comp (dualOrder n),Fintype.sum_sum_type]
  simp only [opposite,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,zero_mul,
    sum_const_zero,add_zero]
  rw [show (n:ℝ)*(H*(Module.finrank ℚ K*δ)) =
      ∑ _ : Fin n, H*(Module.finrank ℚ K*δ) by simp,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h₁ := sum_le_sum (s:=univ) fun σ _ => hγ σ i
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Embeddings.card,
    nsmul_eq_mul,nsmul_eq_mul] at h₁
  rw [rowRate_eq,rowRate_eq]
  have hp := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hh i).2)
  have hq := mul_nonneg (sub_nonneg.mpr (hh i).2) (hj (dualOrder n (Sum.inl i)))
  have hr := mul_nonneg (hh i).1 (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ K)) hd)
  linarith only [hp,hq,hr]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.dual_bill
