import MeanConvolution

namespace Erdos137.Shift
open Real Finset
open scoped ArithmeticFunction
noncomputable section
local notation "γ" => Real.eulerMascheroniConstant

theorem log_lower (n : ℕ) (y : ℝ) (hy : 0 < y) :
    n * log y - y ≤ ∑ i ∈ Ioc 0 n, log (i:ℝ) := by
  induction n generalizing y with
  | zero => simp [hy.le]
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n),Nat.cast_succ]
    have hp : (0:ℝ) < n+1 := by positivity
    have ht := log_le_sub_one_of_pos (div_pos hy hp)
    rw [log_div hy.ne' hp.ne'] at ht
    have hd := mul_le_mul_of_nonneg_left ht hp.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at hd
    nlinarith [ih _ hp]

theorem log_bracket {y : ℝ} (hy : 1 ≤ y) :
    y * log y - 2*y ≤ ∑ i ∈ Ioc 0 ⌊y⌋₊, log (i:ℝ) ∧
    (∑ i ∈ Ioc 0 ⌊y⌋₊, log (i:ℝ)) ≤ y * log y := by
  have hp : 0 < y := by linarith
  constructor
  · apply le_trans _ (log_lower ⌊y⌋₊ y hp)
    nlinarith [mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one y).le (log_nonneg hy),
      log_le_sub_one_of_pos hp]
  · apply le_trans (b := ∑ _i ∈ Ioc 0 ⌊y⌋₊, log y)
    · refine sum_le_sum fun i hi => ?_
      have hn := mem_Ioc.mp hi
      exact log_le_log (Nat.cast_pos.mpr hn.1) ((Nat.cast_le.mpr hn.2).trans (Nat.floor_le hp.le))
    · rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hp.le) (log_nonneg hy)

theorem floor_conv {y : ℝ} (hy : 1 ≤ y) :
    0 ≤ y * mangoldtSum y - (∑ i ∈ Ioc 0 ⌊y⌋₊, log (i:ℝ)) ∧
    y * mangoldtSum y - (∑ i ∈ Ioc 0 ⌊y⌋₊, log (i:ℝ)) ≤ Chebyshev.psi y := by
  rw [log_conv,mangoldtSum,mul_sum,← sum_sub_distrib,Chebyshev.psi]
  have ht (d : ℕ) (_ : d ∈ Ioc 0 ⌊y⌋₊) :
      0 ≤ y*(Λ d/d) - Λ d*(↑(⌊y⌋₊/d):ℝ) ∧ y*(Λ d/d) - Λ d*(↑(⌊y⌋₊/d):ℝ) ≤ Λ d := by
    rw [← Nat.floor_div_natCast,show y*(Λ d/d) - Λ d*(⌊y/d⌋₊:ℝ) =
      Λ d*(y/d - ⌊y/d⌋₊) by ring]
    have hd : 0 ≤ y/(d:ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg d)
    have hn := ArithmeticFunction.vonMangoldt_nonneg (n:=d)
    exact ⟨mul_nonneg hn (sub_nonneg.mpr (Nat.floor_le hd)),
      mul_le_of_le_one_right hn (by linarith [Nat.lt_floor_add_one (y/d)])⟩
  exact ⟨sum_nonneg fun d hd => (ht d hd).1,sum_le_sum fun d hd => (ht d hd).2⟩

theorem mangoldt_bound {y : ℝ} (hy : 1 ≤ y) : |log y - mangoldtSum y| ≤ 8 := by
  have hp : 0 < y := by linarith
  obtain ⟨ha,hb⟩ := floor_conv hy
  obtain ⟨hc,hd⟩ := log_bracket hy
  have he := Chebyshev.psi_le_const_mul_self hp.le
  have hg := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)) hp.le
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith

theorem mertens_bound {y : ℝ} (hy : 1 ≤ y) : |mertens y| ≤ 9 := by
  have h := abs_le.mp (mangoldt_bound hy)
  rw [mertens,abs_le]
  constructor <;> linarith [gamma_bounds.1,gamma_bounds.2]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.mertens_bound
