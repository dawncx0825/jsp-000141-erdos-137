import JSP300.Complement

namespace Erdos364.ArchRoot
open Real Erdos364.Score
noncomputable section

def allowance (n k : ℕ) : ℝ :=
  if k ≤ 8 then 2*exp (-2*h n)
  else (2/(k:ℝ)) * ((12-(k:ℝ))*exp (-2*h n))

variable {n k : ℕ}

theorem off_le {ι : Type*} [Fintype ι] [Nonempty ι] {t : ι → ℂ} {I : ℂ}
    (hn : 1 < n) (hi : I^2 = -1) (ht : Function.Injective t)
    (he : ∀ i, (t i)^12-1 = 2*I*n*(t i)^6) :
    ‖frameOff t‖ ≤ allowance n (Fintype.card ι) := by
  unfold allowance
  split
  · exact frame_bound hn hi he
  · exact complement_bound hn hi ht he

theorem allowance_bound (hn : 1 < n) (hl : 27.4 ≤ log n)
    (hk : 2 ≤ k) (hk' : k ≤ 12) :
    0 ≤ allowance n k ∧ allowance n k ≤ 1/2 := by
  have h1 : (k:ℝ) ≤ 12 := by exact_mod_cast hk'
  have h2 : exp (-2*h n) ≤ 1/90 := by
    nlinarith only [decay hn hl,mul_le_mul_of_nonneg_right hl (exp_pos (-2*h n)).le]
  unfold allowance
  split
  · exact ⟨by positivity,by linarith⟩
  · rename_i h3
    have h4 : 9 ≤ (k:ℝ) := by exact_mod_cast (by omega : 9 ≤ k)
    have h5 : 0 ≤ 12-(k:ℝ) := by linarith
    refine ⟨by positivity,?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h2 h5,h4]

theorem allowance_cost (hn : 1 < n) (hl : 27.4 ≤ log n)
    (hk : 2 ≤ k) (hk' : k ≤ 12) {W : ℝ} (hw : W ≤ 2/√3*log n) :
    (7/√3)*log ((k:ℝ)/2) + 2*allowance n k*W ≤ (7/√3)*log 6 := by
  have ha := (allowance_bound hn hl hk hk').1
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 2*allowance n k by positivity))).trans ?_
  unfold allowance
  split
  · rename_i h8
    have h8' : (k:ℝ) ≤ 8 := by exact_mod_cast h8
    have hu := error_bound (k:=8) hn hl (by decide) (by decide) (by decide)
    simp only [errorTerm,show (8:ℕ) ≠ 12 by decide,ite_false] at hu
    have hlog := log_le_log (by positivity : 0 < (k:ℝ)/2)
      (show (k:ℝ)/2 ≤ (↑(8:ℕ):ℝ)/2 by push_cast; linarith)
    linarith only [hu,mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ) ≤ 7/√3)]
  · rename_i h8
    have h9 : 9 ≤ (k:ℝ) := by exact_mod_cast (by omega : 9 ≤ k)
    have h12 : (k:ℝ) ≤ 12 := by exact_mod_cast hk'
    have hdiff : (12-(k:ℝ))/12 ≤ log 6 - log ((k:ℝ)/2) := by
      have h := log_le_sub_one_of_pos (by positivity : 0 < ((k:ℝ)/2)/6)
      rw [log_div (by positivity) (by norm_num)] at h
      linarith
    have hcost : 8*((12-(k:ℝ))*(log n*exp (-2*h n))) ≤
        7*(k:ℝ)*(log 6-log ((k:ℝ)/2)) := by
      have hd := mul_le_mul_of_nonneg_left (decay hn hl) (sub_nonneg.mpr h12)
      have hm := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ (k:ℝ))
      have hx := mul_le_mul_of_nonneg_right h9 (sub_nonneg.mpr h12)
      linarith only [hd,hm,hx,h12]
    field_simp
    rw [← neg_mul]
    linarith only [hcost]

def IndexEstimate : Prop :=
  ∀ n : ℕ, Triple n → 27.4 ≤ log n → ∃ (k : ℕ) (W : ℝ), 2 ≤ k ∧ k ≤ 12 ∧
    W ≤ 2/√3*log n ∧
    total n ≤ (7/√3)*(2*splitHeight n + log ((k:ℝ)/2) + log 8 + log 12 + 4*theta)
      + 2*allowance n k*W

theorem comparison_of_index (idx : IndexEstimate) : Comparison := by
  intro n hn hl
  obtain ⟨k,W,hk,hk',hw,h⟩ := idx n hn hl
  refine ⟨12,by decide,by decide,by decide,?_⟩
  rw [show errorTerm n 12 = 0 by simp [errorTerm],show (↑(12:ℕ):ℝ)/2=6 by norm_num]
  linarith only [h,allowance_cost hn.big hl hk hk' hw]

end
end Erdos364.ArchRoot
