import GeomGamma
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos137.Trace
open Complex Filter Topology Finset
noncomputable section

private theorem fraction_bound {r k N w : ℝ} (hr : 0 ≤ r) (hk : 0 < k) (hN : r ≤ N)
    (hw : k ≤ w) (hu : r ≤ 2*w) :
    r/(k*w) ≤ 3*(1/k-1/(k+N)) := by
  have h1 : 0 < w := hk.trans_le hw
  have h2 : 0 ≤ N := hr.trans hN
  have h3 : 0 < k+N := by positivity
  have ha := mul_le_mul hN hw hk.le h2
  have hb := mul_le_mul_of_nonneg_right hu h2
  field_simp
  nlinarith

theorem psi_majorant (j : ℕ) {z : ℂ} (hz : 0 < z.re) {N : ℕ} (hN : ‖z‖ ≤ N) :
    ‖psiTerm j z‖ ≤ 3*(1/((j+1:ℕ):ℝ)-1/(((j+1:ℕ):ℝ)+N)) := by
  rw [psi_norm j (by linarith)]
  have hw : ((j+1:ℕ):ℝ) ≤ ‖z+((j+1:ℕ):ℂ)‖ := by
    apply le_trans _ (re_le_norm _)
    rw [add_re,natCast_re]
    linarith
  apply fraction_bound (norm_nonneg _) (by positivity) hN hw
  have ht := norm_sub_le (z+((j+1:ℕ):ℂ)) ((j+1:ℕ):ℂ)
  rw [add_sub_cancel_right,norm_natCast] at ht
  linarith

private theorem reciprocal_sum (m N : ℕ) :
    (∑ j ∈ range m, (1/((j+1:ℕ):ℝ)-1/(((j+1:ℕ):ℝ)+N))) =
      (harmonic m:ℝ) + (harmonic N:ℝ) - (harmonic (m+N):ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.succ_add,harmonic_succ,harmonic_succ (m+N)]
    simp only [Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one,one_div,
      add_right_comm (m:ℝ) 1 (N:ℝ)]
    ring

theorem psi_sum_bound {z : ℂ} (hz : 0 < z.re) :
    (∑' k, ‖psiTerm k z‖) ≤ 3*(1+Real.log (1+‖z‖)) := by
  let N := ⌈‖z‖⌉₊
  have hN : ‖z‖ ≤ (N:ℝ) := Nat.le_ceil _
  have hpos : 0 < (N:ℝ) := hz.trans_le ((re_le_norm z).trans hN)
  have hN' : (N:ℝ) ≤ 1+‖z‖ := by
    rw [add_comm]
    exact (Nat.ceil_lt_add_one (norm_nonneg z)).le
  have hm : Monotone (fun n : ℕ => (harmonic n:ℝ)) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
    exact le_add_of_nonneg_right (by positivity)
  apply le_of_tendsto ((gaussLog_series hz).2.1.norm.hasSum.tendsto_sum_nat)
  refine Eventually.of_forall fun m => ?_
  calc
    _ ≤ ∑ j ∈ range m, 3*(1/((j+1:ℕ):ℝ)-1/(((j+1:ℕ):ℝ)+N)) :=
      sum_le_sum fun j _ => psi_majorant j hz hN
    _ = 3*((harmonic m:ℝ)+(harmonic N:ℝ)-(harmonic (m+N):ℝ)) := by
      rw [← mul_sum,reciprocal_sum]
    _ ≤ _ := by
      have hm' : (harmonic m:ℝ) ≤ (harmonic (m+N):ℝ) := hm (Nat.le_add_right m N)
      linarith [harmonic_le_one_add_log N,Real.log_le_log hpos hN']

theorem digamma_bound {z : ℂ} (hz : 1/4 ≤ z.re) :
    ‖digamma z‖ ≤ 8+3*Real.log (1+‖z‖) := by
  have hp : 0 < z.re := by linarith
  have hγ : ‖(Real.eulerMascheroniConstant:ℂ)‖ ≤ 1 := by
    rw [norm_real,Real.norm_of_nonneg (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hi : ‖z⁻¹‖ ≤ 4 := by
    rw [norm_inv,← one_div]
    exact (div_le_iff₀ (hp.trans_le (re_le_norm z))).mpr (by linarith [re_le_norm z])
  have ht := (norm_tsum_le_tsum_norm (gaussLog_series hp).2.1.norm).trans (psi_sum_bound hp)
  rw [digamma_series hp]
  exact (norm_sub_le _ _).trans (by
    have hn := norm_sub_le (∑' k, psiTerm k z) (Real.eulerMascheroniConstant:ℂ)
    linarith)

end
end Erdos137.Trace
#print axioms Erdos137.Trace.digamma_bound
