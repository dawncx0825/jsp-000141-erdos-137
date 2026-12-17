import ShiftRank

namespace Erdos137.Shift
open Real MeasureTheory Filter Topology Set
noncomputable section

def envelope (C D : ℝ) (e : ℝ → ℝ) (X u : ℝ) :=
  C * (major X u/u^2) + D / X * (1/u) + |e X| * (1/u^2)

variable {a X : ℝ} (C D : ℝ) (e : ℝ → ℝ)

lemma inv_int (ha : 0 < a) (hx : a ≤ X) (n : ℕ) :
    IntervalIntegrable (fun u => 1/u^n) volume a X :=
  (continuousOn_const.div (continuousOn_id.pow n) (fun _ h =>
    pow_ne_zero n ((lt_min ha (ha.trans_le hx)).trans_le h.1).ne')).intervalIntegrable

lemma first_int (ha : 0 < a) (hx : a ≤ X) :
    IntervalIntegrable (fun u => 1/u) volume a X := by simpa using inv_int ha hx 1

lemma envelope_int (ha : 0 < a) (hx : a ≤ X) :
    IntervalIntegrable (envelope C D e X) volume a X :=
  (((major_int ha hx).const_mul _).add ((first_int ha hx).const_mul _)).add
    ((inv_int ha hx 2).const_mul _)

lemma envelope_value (ha : 0 < a) (hx : a ≤ X) :
    (∫ u in a..X, envelope C D e X u) =
      C * (∫ u in a..X, major X u/u^2) + D*(log X / X - log a / X) +
        |e X| *(1/a - 1/X) := by
  have hp := ha.trans_le hx
  have h1 := (major_int ha hx).const_mul C
  have h2 := (first_int ha hx).const_mul (D/X)
  have h3 := (inv_int ha hx 2).const_mul |e X|
  unfold envelope
  rw [intervalIntegral.integral_add (h1.add h2) h3,intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_one_div_of_pos ha hp,
    Real.log_div hp.ne' ha.ne',inv_integral ha hp]
  ring

theorem envelope_limit (ha : 0 < a) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun X => ∫ u in a..X, envelope C D e X u) atTop (𝓝 0) := by
  have h1 := (major_vanish ha).const_mul C
  have h2 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.sub
    (tendsto_const_nhds.div_atTop (a:=log a) tendsto_id)).const_mul D
  have h3 := he.abs.mul (show Tendsto (fun X => 1/a - 1/X) atTop (𝓝 (1/a)) by
    simpa using (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) tendsto_id).const_sub (1/a))
  have h := (h1.add h2).add h3
  simp only [mul_zero,abs_zero,zero_mul,sub_zero,add_zero] at h
  exact h.congr' ((eventually_ge_atTop a).mono fun _ hx => (envelope_value C D e ha hx).symm)

theorem envelope_test {g : ℝ → ℝ → ℝ} (ha : 0 < a) (he : Tendsto e atTop (𝓝 0))
    (hg : ∀ᶠ X in atTop, ∀ᵐ u : ℝ, u ∈ Ioc a X → |g X u| ≤ envelope C D e X u) :
    Tendsto (fun X => ∫ u in a..X, g X u) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (envelope_limit C D e ha he)
  filter_upwards [hg,eventually_ge_atTop a] with X hh hx
  exact intervalIntegral.norm_integral_le_of_norm_le hx
    (by simpa only [Real.norm_eq_abs] using hh) (envelope_int C D e ha hx)

end
end Erdos137.Shift
#print axioms Erdos137.Shift.envelope_test
