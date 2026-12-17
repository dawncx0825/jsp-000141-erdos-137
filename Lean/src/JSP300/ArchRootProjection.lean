import JSP300.ArchRoot

namespace Erdos364.ArchRoot
open Real Erdos364.Score Finset
noncomputable section

variable {n : ℕ} {z I : ℂ}

/-- Entries of the projector of the split row (z,1). The upper-right
entry is the conjugate of the lower-left entry off. -/
def top (z : ℂ) : ℝ := ‖z‖^2/(1+‖z‖^2)
def bottom (z : ℂ) : ℝ := 1/(1+‖z‖^2)
def off (z : ℂ) : ℂ := z/↑(1+‖z‖^2 : ℝ)

lemma trace_one (z : ℂ) : top z + bottom z = 1 := by
  unfold top bottom
  rw [← add_div,add_comm (‖z‖^2),div_self (by positivity)]

lemma diag_swap (hz : z ≠ 0) : top (star z)⁻¹ = bottom z := by
  have hpos := norm_pos_iff.mpr hz
  unfold top bottom
  rw [norm_inv,norm_star]
  field_simp; ring

lemma off_norm (z : ℂ) : ‖off z‖ = ‖z‖/(1+‖z‖^2) := by
  rw [off,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

lemma off_exact (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    ‖off z‖ = 1/(exp (2*h n)+exp (-2*h n)) := by
  have hm : exp (2*h n)*exp (-2*h n) = 1 := by
    rw [← exp_add,show 2*h n + -2*h n = 0 by ring,exp_zero]
  rw [off_norm,div_eq_div_iff (by positivity) (by positivity)]
  rcases modulus hn hi he with hz|hz <;> rw [hz] <;> nlinarith only [hm]

lemma off_bound (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    ‖off z‖ ≤ exp (-2*h n) := by
  rw [off_exact hn hi he,neg_mul,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (by positivity))

lemma off_rot {ω : ℂ} (hω : ‖ω‖ = 1) (z : ℂ) : off (ω*z) = ω * off z := by
  rw [off,off,norm_mul,hω,one_mul,mul_div_assoc]

variable {ι : Type*} [Fintype ι] {t : ι → ℂ}

/-- Normalization 2/k, where k is the relative field degree. -/
def frameOff (t : ι → ℂ) : ℂ :=
  (↑((2:ℝ)/Fintype.card ι):ℂ) * ∑ i, off (t i)

theorem diagonal [Nonempty ι] (ht : ∀ i, t i ≠ 0)
    (perm : Equiv.Perm ι) (hs : ∀ i, t (perm i) = (star (t i))⁻¹) :
    ((2:ℝ)/Fintype.card ι) * ∑ i, top (t i) = 1 ∧
    ((2:ℝ)/Fintype.card ι) * ∑ i, bottom (t i) = 1 := by
  have he : ∑ i, top (t i) = ∑ i, bottom (t i) := by
    calc
      _ = ∑ i, top (t (perm i)) := (Equiv.sum_comp perm (fun i => top (t i))).symm
      _ = _ := by apply sum_congr rfl; intro i _; rw [hs,diag_swap (ht i)]
  have htrace : (∑ i, top (t i)) + (∑ i, bottom (t i)) = Fintype.card ι := by
    rw [← sum_add_distrib]
    simp [trace_one]
  rw [he] at htrace ⊢
  have hpos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor <;> rw [div_mul_eq_mul_div,div_eq_iff hpos.ne'] <;> linarith

theorem frame_bound [Nonempty ι] (hn : 1 < n) (hi : I^2 = -1)
    (he : ∀ i, (t i)^12-1 = 2*I*n*(t i)^6) :
    ‖frameOff t‖ ≤ 2*exp (-2*h n) := by
  have hpos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [frameOff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ ≤ ((2:ℝ)/Fintype.card ι) * ((Fintype.card ι : ℝ)*exp (-2*h n)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      exact (sum_le_sum (fun i _ => off_bound hn hi (he i))).trans (by simp)
    _ = _ := by field_simp

theorem frame_zero {ω : ℂ} (hω : ‖ω‖ = 1) (hne : ω ≠ 1)
    (perm : Equiv.Perm ι) (hs : ∀ i, t (perm i) = ω*t i) : frameOff t = 0 := by
  have h0 : (ω-1)*∑ i, off (t i) = 0 := by
    rw [sub_mul,one_mul,sub_eq_zero,mul_sum]
    calc
      _ = ∑ i, off (t (perm i)) := by apply sum_congr rfl; intro i _; rw [hs,off_rot hω]
      _ = _ := Equiv.sum_comp perm (fun i => off (t i))
  rw [frameOff,(mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne),mul_zero]

end
end Erdos364.ArchRoot
