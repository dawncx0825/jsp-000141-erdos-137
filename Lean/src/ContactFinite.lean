import ContactArch

namespace Erdos137.Mixed
open Real MeasureTheory Set
noncomputable section

/-- In reciprocal frequency, each layer occupies a single half-open interval. -/
def layer (a t : ℝ) := (Ioc a 1).indicator (fun _ => (1:ℝ)) t

def profile (t : ℝ) := layer (3/25) t + layer (3/10) t

def overlap (h : ℝ) := ∫ t : ℝ, profile t * profile (h*t)

private lemma layers (a c : ℝ) {h : ℝ} (hh : 0 < h) :
    (fun t => layer a t * layer c (h*t)) =
      (Ioc (max a (c/h)) (min 1 (1/h))).indicator (fun _ => (1:ℝ)) := by
  ext t
  simp only [layer, indicator, mem_Ioc, max_lt_iff, le_min_iff,
    div_lt_iff₀ hh, le_div_iff₀ hh, mul_comm t h]
  split_ifs <;> simp_all

private lemma layers_integrable (a c : ℝ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun t => layer a t * layer c (h*t)) := by
  rw [layers a c hh]
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact integrableOn_const measure_Ioc_lt_top.ne

def overlapLength (a c h : ℝ) := max (min 1 (1/h) - max a (c/h)) 0

private lemma layers_integral (a c : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ t : ℝ, layer a t * layer c (h*t)) = overlapLength a c h := by
  rw [layers a c hh, integral_indicator measurableSet_Ioc, setIntegral_const, volume_real_Ioc,
    smul_eq_mul, mul_one]
  rfl

private lemma layers_add (c : ℝ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun t => layer (3/25) t * layer c (h*t) + layer (3/10) t * layer c (h*t)) :=
  (layers_integrable (3/25) c hh).add (layers_integrable (3/10) c hh)

theorem overlap_integrable {h : ℝ} (hh : 0 < h) :
    Integrable (fun t => profile t * profile (h*t)) := by
  simp only [profile,add_mul,mul_add]
  exact (layers_add (3/25) hh).add (layers_add (3/10) hh)

theorem overlap_eq {h : ℝ} (hh : 0 < h) :
    overlap h = overlapLength (3/25) (3/25) h + overlapLength (3/25) (3/10) h +
      (overlapLength (3/10) (3/25) h + overlapLength (3/10) (3/10) h) := by
  simp only [overlap, profile, add_mul, mul_add]
  rw [integral_add (layers_add (3/25) hh) (layers_add (3/10) hh),
    integral_add (layers_integrable _ _ hh) (layers_integrable _ _ hh),
    integral_add (layers_integrable _ _ hh) (layers_integrable _ _ hh)]
  simp only [layers_integral _ _ hh]
  ring

theorem overlap_cutoff {h : ℝ} (hh : 25 ≤ 3*h) : overlap h = 0 := by
  have hpos : 0 < h := by linarith
  have hu : 1/h ≤ 3/25 := (div_le_iff₀ hpos).mpr (by linarith)
  have hz (a c : ℝ) (ha : 3/25 ≤ a) : overlapLength a c h = 0 := by
    apply max_eq_right
    exact sub_nonpos.mpr ((min_le_right _ _).trans (hu.trans (ha.trans (le_max_left _ _))))
  rw [overlap_eq hpos]
  simp only [hz (3/25) _ le_rfl, hz (3/10) _ (by norm_num), add_zero]

theorem orderSquare_eq : (∫ t : ℝ, profile t ^ 2) = orderSquare := by
  have he : (∫ t : ℝ, profile t ^ 2) = overlap 1 := by simp [overlap,pow_two]
  rw [he, overlap_eq (by norm_num)]
  norm_num [overlapLength, min_def, max_def, orderSquare]

theorem contact_two :
    log 2 / 2 * (overlap 2 + overlap 4 + overlap 8) = contact 2 := by
  rw [overlap_eq (by norm_num), overlap_eq (by norm_num), overlap_eq (by norm_num)]
  norm_num [overlapLength, min_def, max_def, contact]
  ring

theorem contact_three : log 3 / 2 * overlap 3 = contact 3 := by
  rw [overlap_eq (by norm_num)]
  norm_num [overlapLength, min_def, max_def, contact]
  ring

theorem cost_integral :
    archIntegral + (log 2 / 2 * (overlap 2 + overlap 4 + overlap 8) +
      log 3 / 2 * overlap 3) + log 12 / 4 * (∫ t : ℝ, profile t ^ 2) = cost := by
  rw [archIntegral_eq, contact_two, contact_three, orderSquare_eq, cost_split]

end
end Erdos137.Mixed
#print axioms Erdos137.Mixed.cost_integral
