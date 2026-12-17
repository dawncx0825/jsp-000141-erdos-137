import ScalarFrameReverse
import OAI.NumberTheory.Beal.Calibration.LatticeApproximation

namespace Erdos137.Scalar.Frame.Reverse
open Finset Matrix NumberField OAI.NumberTheory.Beal
open scoped Classical ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

/-- Simultaneous rounding at all archimedean embeddings, with exact
zeroes above the diagonal and exact prescribed integral diagonal. -/
theorem triangular_round :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (Q : Fin n → ℕ)
      (A : (E →+* ℂ) → Matrix (Fin n) (Fin n) ℂ),
      (∀ σ, (A σ).IsLowerTriangular) → (∀ σ i, A σ i i = 1) →
      (∀ σ i j, A (star σ) i j = conj (A σ i j)) →
      ∃ R : Matrix (Fin n) (Fin n) (𝓞 E),
        R.IsLowerTriangular ∧ (∀ i, R i i = Q i) ∧
        (∀ σ : E →+* ℂ, ∀ i j, ‖σ (R i j:E) - Q i * A σ i j‖ ≤ B) := by
  obtain ⟨B,hB⟩ := ArchApprox.rounding (K:=E)
  refine ⟨max 1 B,le_max_left _ _,fun Q A ht hd hc => ?_⟩
  choose r hr using fun i j => hB (fun σ => (Q i:ℂ)*A σ i j)
    (fun σ => by simp [hc])
  let R : Matrix (Fin n) (Fin n) (𝓞 E) :=
    Matrix.of fun i j => if i < j then 0 else if i = j then Q i else r i j
  have hb : 0 ≤ max 1 B := le_trans zero_le_one (le_max_left _ _)
  refine ⟨R,fun i j hij => ite_eq_left (show i < j from hij),fun i => by simp [R],?_⟩
  intro σ i j
  rcases lt_trichotomy i j with h|h|h
  · simp [R,h,ht σ h,hb]
  · subst j
    simp [R,hd,hb]
  simpa [R,not_lt.mpr h.le,h.ne'] using (hr i j σ).trans (le_max_right (1:ℝ) B)

omit [NumberField E] in
/-- Error on actual rows after replacing the complex triangular
operator by its rounded integral approximation. -/
theorem row_error (R : Matrix (Fin n) (Fin n) (𝓞 E)) (σ : E →+* ℂ)
    (Q : Fin n → ℕ) (A M : Matrix (Fin n) (Fin n) ℂ)
    {B C : ℝ} (hr : ∀ i j, ‖σ (R i j:E) - Q i * A i j‖ ≤ B) (hb : 0 ≤ B)
    (hm : ∀ i j, ‖M i j‖ ≤ C) (i j : Fin n) :
    ‖(R.map (σ.comp (algebraMap (𝓞 E) E)) * M) i j - Q i * (A * M) i j‖ ≤
      n * (B*C) := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h (k : Fin n) :
      ‖σ (R i k:E) * M k j - (Q i:ℂ) * (A i k * M k j)‖ ≤ B*C := by
    rw [← mul_assoc,← sub_mul,norm_mul]
    exact mul_le_mul (hr i k) (hm k j) (norm_nonneg _) hb
  exact (sum_le_sum (s:=univ) (fun k _ => h k)).trans_eq (by simp)

end
end Erdos137.Scalar.Frame.Reverse
