import ContactContinuous
import ContactBase

namespace Erdos137.Relative
open Real MeasureTheory Set
open scoped Interval
noncomputable section

def mixedRate (g h : ℝ → ℝ) (t : ℝ) :=
  (Ioc (3/25:ℝ) (3/10)).indicator g t + (Ioc (3/10:ℝ) 1).indicator h t

def stripIntegral (p : ℝ) (s : ℕ) (g h : ℝ → ℝ) :=
  (p^s)⁻¹ * ∫ t in (1/p)..1, mixedRate g h (t/p^s)

lemma mixedRate_int {g h : ℝ → ℝ} (hg : IntervalIntegrable g volume (3/25) (3/10))
    (hh : IntervalIntegrable h volume (3/10) 1) : Integrable (mixedRate g h) := by
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hg.1).add
    ((integrable_indicator_iff measurableSet_Ioc).mpr hh.1)

theorem stripIntegral_sum {p : ℝ} (hp : 2 ≤ p) {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (3/25) (3/10)) (hh : IntervalIntegrable h volume (3/10) 1) :
    ∑ s ∈ Finset.range 4, stripIntegral p s g h =
      (∫ t in (3/25:ℝ)..3/10, g t) + (∫ t in (3/10:ℝ)..1, h t) := by
  have hp4 : (2:ℝ)^4 ≤ p^4 := pow_le_pow_left₀ (by norm_num) hp _
  have hu : 1/p^4 ≤ 3/25 := (div_le_iff₀ (by linarith : 0 < p^4)).mpr (by linarith)
  have hi := mixedRate_int hg hh
  have he := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun s => 1/p^s) (n := 4) (fun _ _ => hi.intervalIntegrable)
  have hs (s : ℕ) : stripIntegral p s g h =
      ∫ t in (1/p^(s+1))..(1/p^s), mixedRate g h t := by
    unfold stripIntegral
    rw [← smul_eq_mul, intervalIntegral.inv_smul_integral_comp_div (mixedRate g h),
      div_div, pow_succ']
  rw [← neg_neg (∑ s ∈ Finset.range 4, stripIntegral p s g h), ← Finset.sum_neg_distrib]
  simp only [hs, ← intervalIntegral.integral_symm]
  rw [he,pow_zero,div_one,← intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le (by linarith : 1/p^4 ≤ 1), ← integral_indicator measurableSet_Ioc]
  have hm : (Ioc (1/p^4) 1).indicator (mixedRate g h) = mixedRate g h := by
    ext t
    by_cases ht : t ∈ Ioc (1/p^4) 1
    · exact indicator_of_mem ht _
    · have h₁ : t ∉ Ioc (3/25:ℝ) (3/10) := fun h => ht ⟨hu.trans_lt h.1,h.2.trans (by norm_num)⟩
      have h₂ : t ∉ Ioc (3/10:ℝ) 1 := fun h => ht ⟨(hu.trans (by norm_num)).trans_lt h.1,h.2⟩
      simp [mixedRate,h₁,h₂]
  rw [hm]
  unfold mixedRate
  rw [integral_add ((integrable_indicator_iff measurableSet_Ioc).mpr hg.1)
      ((integrable_indicator_iff measurableSet_Ioc).mpr hh.1),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (3/25:ℝ) ≤ 3/10),
    intervalIntegral.integral_of_le (by norm_num : (3/10:ℝ) ≤ 1)]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.stripIntegral_sum
