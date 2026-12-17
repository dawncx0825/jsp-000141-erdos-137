import ShiftFinite

namespace Erdos137.Shift.Pair
open Real MeasureTheory Set
open scoped ArithmeticFunction
noncomputable section
variable {a X K : ℝ} {f g : ℝ → ℝ} {n : ℕ}

/-- Ordered pairing, high row first. -/
def contact (a X : ℝ) (f g : ℝ → ℝ) (n : ℕ) :=
  ∫ u in a..X, f u * g (u/n) / u^2

theorem exchange (ha : 0 < a) (hx : a ≤ X) (hn : 1 ≤ n)
    (hf : ∀ u, 0 < u → u < a → f u = 0) (g : ℝ → ℝ) :
    (∫ u in a..X, if n*u ≤ X then f u * g (n*u) / n / u^2 else 0) = contact a X g f n := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := zero_lt_one.trans_le h1
  let h := (Icc a X).indicator (fun u : ℝ => g u * f (u/n) / u^2)
  have he : (∫ u : ℝ, n*h (n*u)) = contact a X g f n := by
    rw [integral_const_mul,Measure.integral_comp_mul_left h, abs_of_pos (inv_pos.mpr hp),
      smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul,contact,
      intervalIntegral.integral_of_le hx,← integral_Icc_eq_integral_Ioc]
    exact integral_indicator measurableSet_Icc
  rw [← he,intervalIntegral.integral_of_le hx,← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : a ≤ u
  · have ht := le_mul_of_one_le_left (ha.trans_le hu).le h1
    by_cases hz : n*u ≤ X
    · rw [indicator_of_mem (show u ∈ Icc a X from ⟨hu,ht.trans hz⟩),ite_eq_left hz]
      unfold h
      rw [indicator_of_mem (show n*u ∈ Icc a X from ⟨hu.trans ht,hz⟩),mul_div_cancel_left₀ _ hp.ne']
      field_simp
    · simp [h,indicator,mem_Icc,hz]
  · rw [indicator_of_notMem (show u ∉ Icc a X from fun ht => hu ht.1)]
    unfold h
    by_cases ht : n*u ∈ Icc a X
    · have hz : 0 < u := pos_of_mul_pos_right (ha.trans_le ht.1) hp.le
      rw [indicator_of_mem ht,mul_div_cancel_left₀ _ hp.ne',hf _ hz (lt_of_not_ge hu)]
      simp
    · rw [indicator_of_notMem ht,mul_zero]

structure Test (a X : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  zero : ∀ u, 0 < u → u < a → f u = 0
  bound : ∃ K : ℝ, ∀ u, 0 < u → u ≤ X → |f u| ≤ K

lemma int_of_bound (_ha : 0 < a) (hx : a ≤ X) (hf : Measurable f)
    (hb : ∀ u ∈ Icc a X, |f u| ≤ K / a^2) : IntervalIntegrable f volume a X := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  apply ((integrableOn_const (measure_Ioc_lt_top.ne) (C := K / a^2))).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs]
  exact hb u ⟨hu.1.le,hu.2⟩

def down (f g : ℝ → ℝ) (n : ℕ) (u : ℝ) := f u * g (u/n) / u^2
def up (X : ℝ) (f g : ℝ → ℝ) (n : ℕ) (u : ℝ) :=
  if n*u ≤ X then f u * g (n*u) / n / u^2 else 0

theorem down_int (ha : 0 < a) (hx : a ≤ X) (hn : 1 ≤ n)
    (hf : Test a X f) (hg : Test a X g) : IntervalIntegrable (down f g n) volume a X := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := zero_lt_one.trans_le h1
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨D,hD⟩ := hg.bound
  have hm := hf.meas
  have hm' := hg.meas
  refine int_of_bound (K:=C*D) ha hx (by unfold down; fun_prop) ?_
  intro u hu
  have ht := ha.trans_le hu.1
  have he := hD (u/n) (by positivity) ((div_le_self ht.le h1).trans hu.2)
  rw [down,abs_div,abs_of_pos (by positivity : 0 < u^2),abs_mul]
  exact div_le_div₀ (mul_nonneg ((abs_nonneg _).trans (hC u ht hu.2)) ((abs_nonneg _).trans he))
    (mul_le_mul (hC u ht hu.2) he (abs_nonneg _) ((abs_nonneg _).trans (hC u ht hu.2)))
    (by positivity) (by gcongr; exact hu.1)

theorem up_int (ha : 0 < a) (hx : a ≤ X) (hn : 1 ≤ n)
    (hf : Test a X f) (hg : Test a X g) : IntervalIntegrable (up X f g n) volume a X := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := zero_lt_one.trans_le h1
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨D,hD⟩ := hg.bound
  have hm := hf.meas
  have hm' := hg.meas
  have hc := (abs_nonneg _).trans (hC a ha hx)
  have hd := (abs_nonneg _).trans (hD a ha hx)
  refine int_of_bound (K:=C*D) ha hx ?_ ?_
  · exact (show Measurable (fun u => f u * g (n*u) / n / u^2) by fun_prop).indicator
      (show MeasurableSet {u : ℝ | n*u ≤ X} from measurableSet_le (by fun_prop) measurable_const)
  intro u hu
  have ht := ha.trans_le hu.1
  unfold up
  split
  next h =>
    rw [abs_div,abs_of_pos (by positivity : 0 < u^2),abs_div,abs_of_pos hp,abs_mul]
    exact div_le_div₀ (by positivity) ((div_le_self (by positivity) h1).trans
      (mul_le_mul (hC u ht hu.2) (hD _ (by positivity) h) (abs_nonneg _) hc))
      (by positivity) (by gcongr; exact hu.1)
  next => rw [abs_zero]; positivity

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.exchange
#print axioms Erdos137.Shift.Pair.up_int
