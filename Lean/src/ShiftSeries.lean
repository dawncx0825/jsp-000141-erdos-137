import ShiftCircle
import ShiftBernCoeff

namespace Erdos137.Shift
open MeasureTheory Real Set Filter Topology
noncomputable section

local notation "𝕋" => AddCircle (1:ℝ)
local instance one_pos_fact' : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

lemma VC_at (x : ℝ) : VC (x : 𝕋) = (V (Int.fract x) : ℂ) := by
  change AddCircle.liftIco 1 0 (fun y => (V y : ℂ)) (x : 𝕋) = _
  rw [← AddCircle.coe_fract x]
  exact AddCircle.liftIco_coe_apply (by rw [zero_add]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)

lemma freq_ratio (k : ℕ) : log k / freq k ^ 2 = log k / (2*π^2*k^2) / 2 := by
  rw [div_div,freq]
  congr 1
  ring

lemma VC_summable : Summable (fourierCoeff VC) := by
  have h := (Complex.summable_ofReal.mpr (summable_log_coeff.div_const 2))
  have hs := (summable_nat_add_iff 1).mpr h
  apply Summable.of_nat_of_neg
  · apply (summable_nat_add_iff 1).mp
    exact hs.congr fun n => by rw [VC_pos (Nat.succ_pos n),freq_ratio]
  · apply (summable_nat_add_iff 1).mp
    exact hs.congr fun n => by rw [VC_neg (Nat.succ_pos n),freq_ratio]

def oscillation (x : ℝ) (n : ℤ) : ℂ :=
  fourierCoeff VC n • fourier n (x : 𝕋) - fourierCoeff VC n • fourier n ((0:ℝ) : 𝕋)

@[simp] lemma oscillation_zero (x : ℝ) : oscillation x 0 = 0 := by
  simp [oscillation]

lemma oscillation_pair (x : ℝ) (k : ℕ) :
    (oscillation x k + oscillation x (-(k:ℤ))).re =
      log k / (2*π^2*k^2) * (cos (k*(2*π)*x)-1) := by
  rcases eq_zero_or_pos k with rfl|hk
  · simp
  unfold oscillation
  rw [VC_pos hk,VC_neg hk,freq_ratio]
  simp only [smul_eq_mul,fourier_neg,wave, mul_zero, Real.cos_zero,Real.sin_zero,
    Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.conj_re,
    Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,freq]
  ring

theorem V_series (x : ℝ) :
    HasSum (fun k : ℕ => log k / (2*π^2*k^2) * (cos (k*(2*π)*x)-1)) (V (Int.fract x)) := by
  have h (y : ℝ) := has_pointwise_sum_fourier_series_of_summable VC_summable (y : 𝕋)
  have he : HasSum (oscillation x) (VC (x : 𝕋) - VC ((0:ℝ) : 𝕋)) := (h x).sub (h 0)
  have hp := Complex.hasSum_re he.nat_add_neg
  simp only [oscillation_zero,add_zero,VC_at,Int.fract_zero,V_zero,Complex.ofReal_zero,
    sub_zero,Complex.ofReal_re,oscillation_pair] at hp
  exact hp

end
end Erdos137.Shift
#print axioms Erdos137.Shift.V_series
