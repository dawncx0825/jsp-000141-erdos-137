import UpPolarTotals
namespace Erdos137.Calibration
open Finset
open scoped Classical BigOperators
noncomputable section
variable {σ : Type} [Fintype σ] [Nonempty σ]

theorem system_average {b ω A u B J v X n : ℝ} {F R D : σ → ℝ}
    (hb : 0 < b) (hw : 0 < ω) (ha : 0 < A)
    (h : v - b * (ω * (u * (B + A*n*X) - A * (J/2))) ≤
        ∑ s, (Fintype.card σ:ℝ)⁻¹ * (1/2 * F s + 1/2 * R s - D s)) :
    v/(b*ω*A) - (u*(B/A) - J/2 + u*n*X) ≤
      (𝔼 s, F s/(b*ω*A))/2 + (𝔼 s, R s/(b*ω*A))/2 - (𝔼 s, D s/(b*ω*A)) := by
  have hn : 0 < b*ω*A := by positivity
  have hl := div_le_div_of_nonneg_right h hn.le
  rw [sub_div,sum_div] at hl
  have he : (b * (ω * (u * (B + A*n*X) - A * (J/2))))/(b*ω*A) =
      u*(B/A) - J/2 + u*n*X := by field_simp; ring
  rw [he] at hl
  refine hl.trans_eq ?_
  simp only [expect_eq_sum_div_card,sum_div,← sum_add_distrib,← sum_sub_distrib,card_univ]
  exact sum_congr rfl fun i _ => by ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.system_average
