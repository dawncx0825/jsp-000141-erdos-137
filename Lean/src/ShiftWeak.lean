import ShiftSeries
import ShiftBernCut

namespace Erdos137.Shift
open MeasureTheory Real Set Filter Topology
noncomputable section

def pulse (x : ℝ) := signal (Int.fract x)

lemma pulse_period : Function.Periodic pulse 1 := by
  intro x
  simp [pulse,Int.fract_add_one]

lemma pulse_unit : EqOn pulse signal (Ioo 0 1) := by
  intro x hx
  rw [pulse,Int.fract_eq_self.mpr ⟨hx.1.le,hx.2⟩]

lemma pulse_int (a b : ℝ) : IntervalIntegrable pulse volume a b := by
  refine pulse_period.intervalIntegrable₀ one_ne_zero (signal_int.congr_uIoo ?_) a b
  rw [uIoo_of_le zero_le_one]
  exact pulse_unit.symm

lemma pulse_affine_int {A : ℝ} (hA : A ≠ 0) (B a b : ℝ) :
    IntervalIntegrable (fun t => pulse (A*t+B)) volume a b := by
  have hi : IntervalIntegrable (fun t => pulse (t+B)) volume (A*a) (A*b) :=
    (IntervalIntegrable.comp_add_right_iff (c:=B)).mpr (pulse_int _ _)
  simpa only [mul_div_cancel_left₀ _ hA] using (IntervalIntegrable.comp_mul_left_iff hA).mpr hi

lemma pulse_primitive (x : ℝ) : (∫ t in (0:ℝ)..x, pulse t) = logCosPrimitive x := by
  have hm : (∫ t in (0:ℝ)..1, pulse t) = 0 :=
    (intervalIntegral.integral_congr_Ioo_of_le zero_le_one pulse_unit).trans signal_mean
  have hz := pulse_period.intervalIntegral_add_zsmul_eq ⌊x⌋ (Int.fract x) pulse_int
  rw [pulse_period.intervalIntegral_add_eq _ 0,zero_add,hm,smul_zero,zsmul_eq_mul,mul_one,
    Int.fract_add_floor] at hz
  rw [← intervalIntegral.integral_add_adjacent_intervals (pulse_int 0 (Int.fract x))
    (pulse_int _ x),hz,add_zero,logCosPrimitive,(V_series x).tsum_eq]
  exact intervalIntegral.integral_congr_Ioo_of_le (Int.fract_nonneg _)
    (pulse_unit.mono (Ioo_subset_Ioo_right (Int.fract_lt_one x).le))

theorem pulse_affine {A : ℝ} (hA : A ≠ 0) (B a b : ℝ) :
    (∫ t in a..b, pulse (A*t+B)) = (logCosPrimitive (A*b+B) - logCosPrimitive (A*a+B))/A := by
  rw [intervalIntegral.integral_comp_mul_add pulse hA B,
    ← intervalIntegral.integral_add_adjacent_intervals (pulse_int _ 0) (pulse_int 0 _),
    intervalIntegral.integral_symm 0 (A*a+B),pulse_primitive,pulse_primitive,smul_eq_mul]
  ring

theorem weak_fourier {A : ℝ} (hA : 0 < A) (B : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun X : ℝ => ∫ t in a..b, sawCut A B X t)
      atTop (𝓝 (∫ t in a..b, signal (Int.fract (A*t+B)))) := by
  exact (pulse_affine hA.ne' B a b).symm ▸ sawCut_limit hA B ha hab

end
end Erdos137.Shift
#print axioms Erdos137.Shift.pulse_affine_int
#print axioms Erdos137.Shift.weak_fourier
