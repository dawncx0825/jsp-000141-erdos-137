import Erdos137.HeightCoeffs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Erdos137.Mixed
open Real MeasureTheory Set
open scoped Interval
noncomputable section

/-- The order-one and order-two pivot lower bounds, in reciprocal frequency.
All three inputs are measured in units of log p. -/
def orderOne (c x t : ℝ) := min (x/2/t) (c-x/2/t)
def orderTwo (c d x t : ℝ) := min (x/t) (min d (2*c-x/t))

/-- The net local contribution before multiplication by log p. -/
def net (c d x : ℝ) :=
  (∫ t in (3/25:ℝ)..3/10, orderOne c x t) +
  (∫ t in (3/10:ℝ)..1, orderTwo c d x t) - x*log 2

variable {a b c d w r : ℝ}

private theorem contDiv (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    ContinuousOn (fun t => x/t) [[a,b]] :=
  continuousOn_const.div continuousOn_id
    (fun _ hx => ne_of_mem_of_not_mem hx (notMem_uIcc_of_lt ha hb))

private theorem intOne (ha : 0 < a) (hb : 0 < b) (c x : ℝ) :
    IntervalIntegrable (orderOne c x) volume a b :=
  ((contDiv ha hb (x/2)).inf (continuousOn_const.sub (contDiv ha hb (x/2)))).intervalIntegrable

private theorem intTwo (ha : 0 < a) (hb : 0 < b) (c d x : ℝ) :
    IntervalIntegrable (orderTwo c d x) volume a b :=
  ((contDiv ha hb x).inf (continuousOn_const.inf
    (continuousOn_const.sub (contDiv ha hb x)))).intervalIntegrable

private theorem intDiv (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (∫ t in a..b, x/t) = x*log (b/a) := by
  simp only [div_eq_mul_inv x,intervalIntegral.integral_const_mul,integral_inv_of_pos ha hb]

theorem firstBand (hc : 0 ≤ c) (hw : 3/25 ≤ w) (hw' : w ≤ 3/10) :
    (∫ t in (3/25:ℝ)..3/10, orderOne c (w*c) t) =
      c*(w-3/25 + w/2*log ((3/10)*(3/25)/w^2)) := by
  have hp : 0 < w := by linarith
  have h₁ : (∫ t in (3/25:ℝ)..w, orderOne c (w*c) t) =
      (w-3/25)*c - (w*c/2)*log (w/(3/25)) := by
    have he : (∫ t in (3/25:ℝ)..w, orderOne c (w*c) t) =
        ∫ t in (3/25:ℝ)..w, c - w*c/2/t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hw] at ht
      have ht' : 0 < t := by linarith [ht.1]
      have hu : c/2 ≤ w*c/2/t :=
        (le_div_iff₀ ht').mpr (by nlinarith [mul_le_mul_of_nonneg_right ht.2 hc])
      exact min_eq_right (by linarith)
    rw [he,intervalIntegral.integral_sub intervalIntegrable_const
      (contDiv (by norm_num) hp _).intervalIntegrable,
      intervalIntegral.integral_const,smul_eq_mul,intDiv (by norm_num) hp]
  have h₂ : (∫ t in w..(3/10:ℝ), orderOne c (w*c) t) =
      (w*c/2)*log ((3/10)/w) := by
    rw [← intDiv hp (by norm_num)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hw'] at ht
    have hu : w*c/2/t ≤ c/2 :=
      (div_le_iff₀ (hp.trans_le ht.1)).mpr (by nlinarith [mul_le_mul_of_nonneg_right ht.1 hc])
    exact min_eq_left (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intOne (by norm_num) hp c (w*c)) (intOne hp (by norm_num) c (w*c)),h₁,h₂,
    log_div hp.ne' (by norm_num),log_div (by norm_num) hp.ne',
    log_div (by norm_num) (pow_ne_zero 2 hp.ne'),log_mul (by norm_num) (by norm_num),log_pow]
  push_cast
  ring

theorem secondBand (hc : 0 ≤ c) (hw : 0 < w) (hr : 0 < r)
    (hd : r*c ≤ d) (hl : 3/10 ≤ w/r) (hu : w/r ≤ 1)
    (hfit : w ≤ (2-r)*(3/10)) :
    c*(r*(w/r-3/10)-w*log (w/r)) ≤
      ∫ t in (3/10:ℝ)..1, orderTwo c d (w*c) t := by
  have hp : 0 < w/r := div_pos hw hr
  have hcap (t : ℝ) (ht : 3/10 ≤ t) : r*c ≤ 2*c-w*c/t := by
    have h : w ≤ (2-r)*t := by nlinarith [show 0 ≤ 2-r by linarith]
    have h' : w*c/t ≤ (2-r)*c :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_le_mul_of_nonneg_right h hc])
    linarith
  have h₁ : (w/r-3/10)*(r*c) ≤
      ∫ t in (3/10:ℝ)..w/r, orderTwo c d (w*c) t := by
    rw [← smul_eq_mul,← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hl intervalIntegrable_const (intTwo (by norm_num) hp _ _ _)
    intro t ht
    refine le_min ?_ (le_min hd (hcap t ht.1))
    apply (le_div_iff₀ (by linarith [ht.1])).mpr
    nlinarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ hr).mp ht.2) hc]
  have h₂ : (w*c)*log (1/(w/r)) ≤
      ∫ t in w/r..1, orderTwo c d (w*c) t := by
    rw [← intDiv hp zero_lt_one]
    apply intervalIntegral.integral_mono_on hu (contDiv hp zero_lt_one _).intervalIntegrable
      (intTwo hp zero_lt_one _ _ _)
    intro t ht
    have h : w*c/t ≤ r*c := (div_le_iff₀ (hp.trans_le ht.1)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp ht.1) hc])
    exact le_min le_rfl (le_min (h.trans hd) (h.trans (hcap t (hl.trans ht.1))))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intTwo (by norm_num) hp c d (w*c)) (intTwo hp zero_lt_one c d (w*c))]
  rw [one_div,log_inv] at h₂
  linarith only [h₁,h₂]

theorem activeNet (hc : 0 ≤ c) (hw : 3/25 ≤ w) (hw' : w ≤ 3/10) (hr : 0 < r)
    (hd : r*c ≤ d) (hl : 3/10 ≤ w/r) (hu : w/r ≤ 1)
    (hfit : w ≤ (2-r)*(3/10)) :
    rate w r * c ≤ 100/79 * net c d (w*c) := by
  rw [net,firstBand hc hw hw',rate]
  linarith only [secondBand hc (by linarith) hr hd hl hu hfit]

theorem inactiveNet (hd : d ≤ 0) : 100/79 * net 0 d 0 = 70/79 * d := by
  simp [net,orderOne,orderTwo,min_eq_right hd,min_eq_left hd,intervalIntegral.integral_const]
  ring

end
end Erdos137.Mixed
#print axioms Erdos137.Mixed.activeNet
