import PriceTagged
namespace Erdos137.Price
open OAI.NumberTheory.Beal Erdos137.Up Finset MeasureTheory
open scoped Classical
noncomputable section

theorem tag_margin (D : Band) {w t ω ε : ℝ} (hw : 0 ≤ w)
    (h : D.hi ≤ D.lo + ε) (ht : t ∈ Set.Ioo (1/D.hi) (1/D.lo))
    (ha : w/t < ω) (hb : ω < w/t+ε) :
    ∀ x ∈ D, |ω - x*w| ≤ ε*(1+w) := by
  intro x hx
  have ht₀ := (one_div_pos.mpr D.hi_pos).trans ht.1
  have hl : D.lo ≤ 1/t := (le_div_iff₀' ht₀).mpr ((lt_div_iff₀ D.pos).mp ht.2).le
  have hh : 1/t ≤ D.hi := (div_le_iff₀' ht₀).mpr ((div_lt_iff₀ D.hi_pos).mp ht.1).le
  have hw₁ : D.lo*w ≤ w/t :=
    (mul_le_mul_of_nonneg_right hl hw).trans_eq (by ring)
  have hw₂ : w/t ≤ D.hi*w :=
    le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hh hw)
  have he : 0 ≤ ε := by linarith only [h,D.lt]
  have hp := mul_le_mul_of_nonneg_right h hw
  have h₀ := mul_le_mul_of_nonneg_right hx.1 hw
  have h₁ := mul_le_mul_of_nonneg_right hx.2.le hw
  apply abs_le.mpr
  constructor <;> linarith only [hp,h₀,h₁,hw₁,hw₂,he,ha,hb]

theorem small_error (w : ℝ) (hw : 0 ≤ w) (n M : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε*(1+w) ≤ 1 ∧
      ∀ d : ℕ, d ≤ M → 3*ε + d*((n:ℝ)/2*(ε*(1+w))+ε) ≤ η := by
  let B := 3+(M:ℝ)*((n:ℝ)/2*(1+w)+1)
  have hb : 0 < B := by unfold B;positivity
  let ε := min (η/B) (1/(1+w))
  have he : 0 < ε := by unfold ε;positivity
  refine ⟨ε,he,(le_div_iff₀ (by positivity)).mp (min_le_right ..),?_⟩
  intro d hd
  have hd' : (d:ℝ) ≤ M := by exact_mod_cast hd
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd' (by positivity))) ?_
  have hk : ε*B ≤ η := (le_div_iff₀ hb).mp (min_le_left ..)
  unfold B at hk
  linarith only [hk]

variable {p : ℝ} (m : Mesh p)
theorem mesh_tag (g : ℝ → ℝ) (hg : IntervalIntegrable g volume (1/p) 1)
    {ε : ℝ} (he : 0 < ε) (x : ↥m.s) :
    ∃ t ∈ Set.Ioo (1/(m.band x).hi) (1/(m.band x).lo),
      onBand (m.band x) g ≤ (m.band x).width * (g t + ε) := by
  refine mean_tag _ _ (hg.mono_set ?_) he
  have hl := one_div_le_one_div_of_le (m.band x).hi_pos (m.top _ x.property)
  have hm := (one_div_lt_one_div_of_lt (m.band x).pos (m.band x).lt).le
  have hh : 1 / (m.band x).lo ≤ 1 := div_le_self one_pos.le (m.ge _ x.property)
  rw [Set.uIcc_of_le hm,Set.uIcc_of_le (hl.trans (hm.trans hh))]
  exact Set.Icc_subset_Icc hl hh

theorem mesh_value (g : ℝ → ℝ) (hg : IntervalIntegrable g volume (1/p) 1)
    {η : ℝ} (hη : 0 < η) :
    (∫ t in 1/p..1, g t) - η ≤
      ∑ i : ↥m.s, (onBand (m.band i) g - (m.band i).width*η) := by
  have hp := zero_lt_one.trans ((m.lt _ m.start).trans_le (m.top _ m.start))
  rw [sum_sub_distrib,inv_mesh m hg,← sum_mul,width_mesh]
  linarith only [mul_nonneg (one_div_pos.mpr hp).le hη.le]
end
end Erdos137.Price
#print axioms Erdos137.Price.small_error
#print axioms Erdos137.Price.mesh_tag
#print axioms Erdos137.Price.mesh_value
