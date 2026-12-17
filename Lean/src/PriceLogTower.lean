import PriceAnchors
namespace Erdos137.Price
open NumberField Finset MeasureTheory Erdos137.Shift Pair Erdos137.Up
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X p : ℝ}
  (V : Actual E) (σ : Gal(E/ℚ))

theorem obs_int {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) :
    IntervalIntegrable (fun t => observe X V σ t / t) volume u v := by
  have he : (fun t => observe X V σ t / t) =
      (Set.Iio X).indicator (fun t => (V σ).eval t / t) := by
    ext t
    simp only [observe,Set.indicator,Set.mem_Iio]
    split <;> simp
  rw [he]
  exact intervalIntegrable_iff.mpr ((eval_first (V σ) hu hv).int.def'.indicator measurableSet_Iio)

theorem obs_scaled {q z : ℝ} (hq : 0 < q) (hz : 1 ≤ z) :
    IntervalIntegrable (fun t => observe X V σ (q*t) / t) volume 1 z ∧
    (∫ t in (1:ℝ)..z, observe X V σ (q*t) / t) = ∫ u in q..q*z, observe X V σ u / u := by
  have he (t : ℝ) : observe X V σ (q*t) / t = q * (observe X V σ (q*t) / (q*t)) := by
    rw [mul_div_assoc',mul_div_mul_left _ _ hq.ne']
  simp_rw [he]
  constructor
  · have hi := obs_int (X:=X) V σ (mul_pos hq one_pos)
      (mul_le_mul_of_nonneg_left hz hq.le)
    simpa only [mul_div_cancel_left₀ _ hq.ne'] using ((IntervalIntegrable.comp_mul_left_iff hq.ne').mpr hi).const_mul q
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left
    (fun u => observe X V σ u / u) hq.ne',smul_eq_mul,mul_inv_cancel_left₀ hq.ne',mul_one]

theorem log_tower (hp : 1 ≤ p) (hx : 1 ≤ X) (r : ℕ) (hr : X ≤ p^(r+1)) :
    (∑ j : Fin (r+1), ∫ t in (1:ℝ)..p, observe X V σ (p^j.val*t) / t) =
      first 1 X (V σ).eval := by
  have hq (j : ℕ) : 0 < p^j := one_pos.trans_le (one_le_pow₀ hp)
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a:=fun j => p^j)
    (n:=r+1) (fun j _ => obs_int (X:=X) V σ (hq j)
      (pow_le_pow_right₀ hp (Nat.le_succ _)))
  rw [← Fin.sum_univ_eq_sum_range,pow_zero] at hs
  simp_rw [fun j : Fin (r+1) => (obs_scaled (X:=X) V σ (hq j.val) hp).2,←pow_succ]
  rw [hs,← intervalIntegral.integral_add_adjacent_intervals
    (obs_int V σ one_pos hx) (obs_int V σ (one_pos.trans_le hx) hr)]
  have he : (∫ u in X..p^(r+1), observe X V σ u / u) = 0 := by
    trans ∫ _ in X..p^(r+1), (0:ℝ)
    · apply intervalIntegral.integral_congr_Ioo_of_le hr
      intro u hu
      simp [observe,hu.1.not_gt]
    simp
  rw [he,add_zero,first]
  apply intervalIntegral.integral_congr_Ioo_of_le hx
  intro t ht
  simp [observe,ht.2]
end
end Erdos137.Price
#print axioms Erdos137.Price.log_tower
