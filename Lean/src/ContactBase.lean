import ContactFinite

namespace Erdos137.Mixed
open Real MeasureTheory Set
noncomputable section

/-- The larger frequency has shift s in the full base band [1,p). The ratio
of larger to smaller frequency is h. The reciprocal of the base frequency is t. -/
def slotOverlap (p h : ℝ) (s : ℕ) :=
  (p^s)⁻¹ * ∫ t in (1/p)..1, profile (t/p^s) * profile (h*(t/p^s))

theorem profile_zero {t : ℝ} (ht : t ∉ Ioc (3/25:ℝ) 1) : profile t = 0 := by
  have hu : t ∉ Ioc (3/10:ℝ) 1 :=
    fun h => ht ⟨lt_trans (by norm_num) h.1, h.2⟩
  simp [profile,layer,ht,hu]

theorem slotOverlap_eq (p h : ℝ) (s : ℕ) :
    slotOverlap p h s =
      ∫ t in (1/p^(s+1))..(1/p^s), profile t * profile (h*t) := by
  unfold slotOverlap
  rw [← smul_eq_mul, intervalIntegral.inv_smul_integral_comp_div
    (fun t => profile t * profile (h*t)), div_div, pow_succ']

theorem slotOverlap_sum {p h : ℝ} (hp : 2 ≤ p) (hh : 0 < h) :
    ∑ s ∈ Finset.range 4, slotOverlap p h s = overlap h := by
  have hp4 : (2:ℝ)^4 ≤ p^4 := pow_le_pow_left₀ (by norm_num) hp _
  have hu : 1/p^4 ≤ 3/25 := (div_le_iff₀ (by linarith : 0 < p^4)).mpr (by linarith)
  have hint := overlap_integrable hh
  have he := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun s => 1/p^s) (n := 4)
      (fun _ _ => hint.intervalIntegrable)
  rw [← neg_neg (∑ s ∈ Finset.range 4, slotOverlap p h s), ← Finset.sum_neg_distrib]
  simp only [slotOverlap_eq, ← intervalIntegral.integral_symm]
  rw [he, pow_zero, div_one, ← intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le (by linarith : 1/p^4 ≤ 1), ← integral_indicator measurableSet_Ioc]
  unfold overlap
  congr 1
  ext t
  by_cases ht : t ∈ Ioc (1/p^4) 1
  · exact indicator_of_mem ht _
  · have hz := profile_zero (t := t) (fun h => ht ⟨hu.trans_lt h.1,h.2⟩)
    simp [hz]

end
end Erdos137.Mixed
#print axioms Erdos137.Mixed.slotOverlap_sum
