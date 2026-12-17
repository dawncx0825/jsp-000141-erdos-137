import JSP300.StabilityMass

namespace Erdos364.Stability
open NumberField Real Finset Erdos364.Score
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {z I ζ : K} {n : ℕ}

/-- Weight multiplier at a ratio of jet bounds q=dᵥ/cᵥ. -/
def factor (q : ℝ) := 2/√3 * √(q*(2-q))

theorem factor_range {q : ℝ} (hq : 1/2 ≤ q) (hq' : q ≤ 1) :
    1 ≤ factor q ∧ factor q ≤ 2/√3 := by
  have h1 : 3/4 ≤ q*(2-q) := by nlinarith
  have h2 : q*(2-q) ≤ 1 := by nlinarith
  have hh := sq_sqrt (show 0 ≤ q*(2-q) by linarith)
  have hh' := sqrt_nonneg (q*(2-q))
  unfold factor
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · exact mul_le_of_le_one_right (by positivity) (by nlinarith)

/-- Unnormalized over each fibre. Each weight already contains the
factor given by the local degree divided by the absolute field degree. -/
def rho (s : Finset (FinitePlace K)) (w : FinitePlace K → ℝ)
    (i : FinitePlace K → Fin 12) :=
  (∑ v ∈ s, w v)/2 -
    (univ : Finset (Fin 12)).sup' univ_nonempty
      (fun j => ∑ v ∈ s.filter (fun v => i v = j), w v)

theorem numerical (hn : 1 < n) (hl : 27.4 ≤ log n) :
    9.69 < (log n-log 6)/2 - 2/√3*(splitHeight n + log 2/2) ∧
    (7/√3)/2 < (9.69:ℝ) := by
  have h2 : log 2 ≤ 0.694 := by linarith [log_two_lt_d9]
  have h6 : log 6 ≤ 1.792 := by
    rw [show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9,log_three_lt_d9]
  have hc : (2:ℝ)/√3 ≤ 1.155 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [root_bounds.1]
  constructor
  · have he := mul_le_mul_of_nonneg_left
      (show splitHeight n + log 2/2 ≤ log n/12 + 0.405 by
        linarith only [split_bound hn hl,h2])
      (show 0 ≤ (2:ℝ)/√3 by positivity)
    have he' := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ log n/12 + 0.405 by linarith only [hl])
    linarith only [he.trans he',hl,h6]
  · rw [div_lt_iff₀ (by norm_num),div_lt_iff₀ (by positivity)]
    linarith only [root_bounds.1]

theorem weight_bounds (h : Triple n) {w : FinitePlace K → ℝ}
    (hw : ∀ v ∈ active K n h.big, mass n v ≤ w v ∧ w v ≤ 2/√3*mass n v) :
    log n-log 6 ≤ ∑ v ∈ active K n h.big, w v ∧
      (∑ v ∈ active K n h.big, w v) ≤ 2/√3*log n := by
  have hb := mass_bounds K h.big
  refine ⟨hb.1.trans (sum_le_sum (fun v hv => (hw v hv).1)),?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hb.2 (by positivity : (0:ℝ) ≤ 2/√3))
  rw [mul_sum]
  exact sum_le_sum (fun v hv => (hw v hv).2)

theorem stability (h : Triple n) (hl : 27.4 ≤ log n)
    (hζ : IsPrimitiveRoot ζ 12) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6)
    {i : FinitePlace K → Fin 12} (hfit : Fitted z ζ n i)
    {w : FinitePlace K → ℝ}
    (hw : ∀ v ∈ active K n h.big, mass n v ≤ w v ∧ w v ≤ 2/√3*mass n v) :
    9.69 < rho (active K n h.big) w i := by
  apply lt_of_lt_of_le (numerical h.big hl).1
  apply sub_le_sub
  · exact div_le_div_of_nonneg_right (weight_bounds h hw).1 (by norm_num)
  apply sup'_le
  intro j _
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_direction h.big hζ hi he hfit j)
    (by positivity : (0:ℝ) ≤ 2/√3))
  rw [mul_sum]
  exact sum_le_sum (fun v hv => (hw v (mem_filter.mp hv).1).2)

theorem chosen (h : Triple n) (hl : 27.4 ≤ log n)
    (hζ : IsPrimitiveRoot ζ 12) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6)
    {q : FinitePlace K → ℝ} (hq : ∀ v ∈ active K n h.big, 1/2 ≤ q v ∧ q v ≤ 1) :
    let w := fun v => factor (q v) * mass n v
    (∑ v ∈ active K n h.big, w v) ≤ 2/√3*log n ∧
    ∃ i, Fitted z ζ n i ∧ (7/√3)/2 < rho (active K n h.big) w i := by
  intro w
  have hw : ∀ v ∈ active K n h.big, mass n v ≤ w v ∧ w v ≤ 2/√3*mass n v := by
    intro v hv
    have hm := (mass_pos h hv).le
    have ht := factor_range (hq v hv).1 (hq v hv).2
    exact ⟨le_mul_of_one_le_left hm ht.1,mul_le_mul_of_nonneg_right ht.2 hm⟩
  obtain ⟨i,hi'⟩ := fitted_exists hζ hi he
  exact ⟨(weight_bounds h hw).2,i,hi',(numerical h.big hl).2.trans
    (stability h hl hζ hi he hi' hw)⟩

end
end Erdos364.Stability
