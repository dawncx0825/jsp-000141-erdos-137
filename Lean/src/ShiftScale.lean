import ShiftMoment

namespace Erdos137.Shift
open Real Set MeasureTheory
noncomputable section

def Good (a X : ℝ) (f : ℝ → ℝ) (b r : ℝ) :=
  IntervalIntegrable (fun u => f u / u) volume a X ∧
  IntervalIntegrable (fun u => f u / u^2) volume a X ∧
  (∫ u in a..X, f u / u) = b ∧ (∫ u in a..X, f u / u^2) = r

variable {a X b r c s : ℝ} {f g : ℝ → ℝ}

lemma Good.sub (hf : Good a X f b r) (hg : Good a X g c s) :
    Good a X (fun u => f u - g u) (b-c) (r-s) := by
  simp only [Good,sub_div]
  exact ⟨hf.1.sub hg.1,hf.2.1.sub hg.2.1,
    by rw [intervalIntegral.integral_sub hf.1 hg.1,hf.2.2.1,hg.2.2.1],
    by rw [intervalIntegral.integral_sub hf.2.1 hg.2.1,hf.2.2.2,hg.2.2.2]⟩

lemma Good.div (hf : Good a X f b r) (d : ℝ) :
    Good a X (fun u => f u/d) (b/d) (r/d) := by
  unfold Good
  have h (u v : ℝ) : f u / d / v = f u / v / d := by ring
  simp only [h,intervalIntegral.integral_div (f:=fun u => f u/u) (r:=d)]
  exact ⟨hf.1.div_const _,hf.2.1.div_const _,by rw [hf.2.2.1],
    by rw [intervalIntegral.integral_div,hf.2.2.2]⟩

lemma Good.floor {A : ℝ} (hA : 0 < A) (ha : 0 < a) (hx : a ≤ X) (hs : A*a ≤ 1) :
    Good a X (fun t => (⌊A*t⌋₊:ℝ)) (baseB (A*X)) (A*baseR (A*X)) := by
  have hi : IntervalIntegrable (fun t => (⌊A*t⌋₊:ℝ)) volume a X :=
    (show Monotone (fun t : ℝ => (⌊A*t⌋₊:ℝ)) from fun _ _ h =>
      Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_left h hA.le))).intervalIntegrable
  have hp (t : ℝ) (ht : t ∈ uIcc a X) : t ≠ 0 :=
    ((lt_min ha (ha.trans_le hx)).trans_le ht.1).ne'
  have hh := mul_le_mul_of_nonneg_left hx hA.le
  refine ⟨?_,?_,?_,?_⟩
  · simp_rw [div_eq_mul_inv]
    exact hi.mul_continuousOn (continuousOn_id.inv₀ hp)
  · simp_rw [div_eq_mul_inv]
    exact hi.mul_continuousOn ((continuousOn_id.pow 2).inv₀ (fun _ h => pow_ne_zero 2 (hp _ h)))
  · have he (u : ℝ) : (⌊A*u⌋₊:ℝ)/u = A*((⌊A*u⌋₊:ℝ)/(A*u)) := by
      rw [mul_div_assoc',mul_div_mul_left _ _ hA.ne']
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left
      (fun t => (⌊t⌋₊:ℝ)/t) hA.ne',baseB_integral (mul_pos hA ha) hs hh,smul_eq_mul,
      mul_inv_cancel_left₀ hA.ne']
  · have he (u : ℝ) : (⌊A*u⌋₊:ℝ)/u^2 = A^2*((⌊A*u⌋₊:ℝ)/(A*u)^2) := by
      rw [mul_pow,mul_div_assoc',mul_div_mul_left _ _ (pow_ne_zero 2 hA.ne')]
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left
      (fun t => (⌊t⌋₊:ℝ)/t^2) hA.ne',baseR_integral (mul_pos hA ha) hs hh,smul_eq_mul]
    field_simp

end
end Erdos137.Shift
#print axioms Erdos137.Shift.Good.floor
