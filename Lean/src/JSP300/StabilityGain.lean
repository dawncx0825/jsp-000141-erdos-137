import JSP300.StabilityIntegral

namespace Erdos364.Stability
open Real Erdos364.Score
noncomputable section
variable {q c d w : ℝ}

lemma factor_sq (h1 : 1/2 ≤ q) (h2 : q ≤ 1) :
    3 * factor q ^ 2 = 4*q*(2-q) := by
  unfold factor
  rw [mul_pow,div_pow,sq_sqrt (by norm_num),sq_sqrt (by nlinarith)]
  ring

theorem optimal_gain (hc : 0 < c) (h1 : 1/2 ≤ d/c) (h2 : d/c ≤ 1)
    (hw : w = factor (d/c)*c) :
    psi c d w - w*log 2 = 2*w - 2*c/√3 := by
  obtain ⟨ht,ht'⟩ := factor_range h1 h2
  have hs := factor_sq h1 h2
  rw [le_div_iff₀ hc] at h1
  rw [div_le_iff₀ hc] at h2
  have h3 : c ≤ w := by rw [hw]; exact le_mul_of_one_le_left hc.le ht
  have h4 : w ≤ 2/√3*c := by rw [hw]; exact mul_le_mul_of_nonneg_right ht' hc.le
  have hw' : 0 < w := hc.trans_le h3
  have hlo : √3/8 ≤ d/w := by
    rw [le_div_iff₀ hw']
    calc
      _ ≤ √3/8*(2/√3*c) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = c/4 := by field_simp; ring
      _ ≤ _ := by linarith
  have hhi : (2*c-d)/w ≤ √3 := by
    rw [div_le_iff₀ hw']
    nlinarith only [h1,h3,hc,root_bounds.1]
  have he : d/w/(√3/8)*((2*c-d)/w/(√3/8)) = 16 := by
    have hsq : 3*w^2 = 4*d*(2*c-d) := by
      rw [hw,mul_pow,← mul_assoc,hs]
      field_simp
    field_simp
    rw [sq_sqrt (by norm_num)]
    linarith
  have hlog : log 16 = log 8 + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  rw [layer_sum (by linarith) hw' hlo hhi,he,hlog]
  ring

lemma finite_gain {m : ℝ} (hm : 2 ≤ m) :
    2*factor ((m-1)/m)*m - 2*m/√3 = gain m := by
  have h0 : 0 < m := by linarith
  have h1 : 1/2 ≤ (m-1)/m := (le_div_iff₀ h0).mpr (by linarith)
  have h2 : (m-1)/m ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
  have hp := (factor_range h1 h2).1
  have hh : (factor ((m-1)/m)*m*√3)^2 = (2*√(m^2-1))^2 := by
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by norm_num),sq_sqrt (by nlinarith)]
    rw [show factor ((m-1)/m)^2 * m^2 * 3 = 3 * factor ((m-1)/m)^2 * m^2 by ring,
      factor_sq h1 h2]
    field_simp
    ring
  have hn : 0 ≤ factor ((m-1)/m) := by linarith
  have he := (pow_left_inj₀ (by positivity : 0 ≤ factor ((m-1)/m)*m*√3)
    (by positivity : 0 ≤ 2*√(m^2-1)) (by decide : (2:ℕ) ≠ 0)).mp hh
  unfold gain
  field_simp
  linarith only [he]

theorem local_score (p m : ℕ) (hm : 2 ≤ m) (l : ℝ) (hl : 0 < l) :
    psi (cp p m*l) (dp p m*l) (wt p m*l) - (wt p m*l)*log 2 = localGain p m*l := by
  obtain ⟨hc,h1,h2⟩ := active_ratios p m hm
  have e : dp p m*l/(cp p m*l) = dp p m/cp p m := mul_div_mul_right _ _ hl.ne'
  rw [optimal_gain (mul_pos hc hl) (by rwa [e]) (by rwa [e]) (by rw [e,wt,mul_assoc])]
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  by_cases hp : p=2
  · subst p
    have hm1 : (m:ℝ)-1 ≠ 0 := by linarith
    norm_num [wt,cp,dp,localGain,hm1,div_self hm1,factor]
    ring
  by_cases h3 : p=3
  · subst p
    have hm0 : m ≠ 0 := by omega
    norm_num [wt,cp,dp,localGain,hm0]
    have e3 : ((m:ℝ)-3/2)/(m-1) = (2*(m-1)-1)/(2*(m-1)) := by
      have hm1 : (m:ℝ)-1 ≠ 0 := by linarith
      field_simp
      ring
    rw [e3,← finite_gain (by linarith : 2 ≤ 2*((m:ℝ)-1))]
    ring
  simp [wt,cp,dp,localGain,hp,h3]
  rw [← finite_gain hm']
  ring

end
end Erdos364.Stability
