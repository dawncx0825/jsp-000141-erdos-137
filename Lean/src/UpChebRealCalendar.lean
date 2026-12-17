import UpChebRealPreset
import UpCalendar
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos137.PrimeSplit
open NumberField Filter Finset Real Erdos137.Up.Calendar
open scoped Classical Topology
noncomputable section

def precision (G : ℕ) := ⌈4 * (log G)^2⌉₊

theorem precision_limit : Tendsto precision atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp go |>.const_mul_atTop
      (by norm_num : (0:ℝ) < 4))

theorem rounding (G : ℕ) :
    1 / (2:ℝ)^precision G ≤ (eps G)^2 := by
  have hh : 4 * (log G)^2 ≤ (precision G:ℝ) := Nat.le_ceil _
  have h2 : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  rw [one_div,show (2:ℝ)^precision G = exp ((precision G:ℝ) * log 2)
    by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)],← exp_neg,
    eps,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (precision G))]

theorem price_bound (D G : ℕ) (hg : 1 ≤ log G) :
    priceBase D (precision G) ≤ (150 * (D:ℝ) + 6) * (log G)^6 ∧
    ((1 + precision G * (D*precision G) : ℕ):ℝ) ≤ (25*(D:ℝ)+1)*(log G)^4 := by
  have h2 : 1 ≤ (log G)^2 := one_le_pow₀ hg
  have h4 : 1 ≤ (log G)^4 := one_le_pow₀ hg
  have hu : (precision G:ℝ) ≤ 5*(log G)^2 := by
    unfold precision
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * (log G)^2 by positivity)]
  have hp : (precision G:ℝ) + 1 ≤ 6*(log G)^2 := by linarith
  have hl : (precision G:ℝ) + 1 ≤ 6*(log G)^6 :=
    hp.trans (by gcongr; norm_num)
  have hm : (precision G:ℝ) * (D * (precision G:ℝ)) ≤ 25*(D:ℝ)*(log G)^4 := by
    calc
      _ ≤ 5*(log G)^2 * (D * (5*(log G)^2)) := by gcongr
      _ = _ := by ring
  constructor
  · unfold priceBase
    linarith [mul_le_mul hm hp (by positivity) (by positivity)]
  · push_cast
    linarith

theorem calendar_presets (K : Type) [Field K] [NumberField K] :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ 0 < D ∧
      ∀ᶠ G : ℕ in atTop, ∀ (p₀ : Nat.Primes) (U : ℝ),
      (150 * (D:ℝ) + 6) * (log G)^6 ≤ U →
      ∃ l : List Nat.Primes, (l.length:ℝ) ≤ (25*(D:ℝ)+1)*(log G)^4 ∧
        (∀ p ∈ l, p ≠ p₀ ∧ Eligible K C p ∧ 4*(log G)^2 < log p.val ∧ log p.val < U) ∧
        0 ≤ U-charge l ∧ U-charge l < (eps G)^2 := by
  obtain ⟨C,D,hC,hD,h⟩ := presets K
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [precision_limit.eventually h,go.eventually (eventually_ge_atTop 1)]
    with G hG hg p₀ U hU
  obtain ⟨hl,hr⟩ := price_bound D G hg
  obtain ⟨l,hl',hp,hlo,hhi⟩ := hG p₀ U (hl.trans hU)
  refine ⟨l,by rwa [hl'],?_,hlo,hhi.trans_le (rounding G)⟩
  intro p hmem
  obtain ⟨hp₀,hpK,hpl,hpu⟩ := hp p hmem
  exact ⟨hp₀,hpK,lt_of_le_of_lt (Nat.le_ceil _) hpl,hpu⟩

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.calendar_presets
