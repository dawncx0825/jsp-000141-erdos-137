import ShiftBern
import ShiftBernCoeff
import Mathlib.Analysis.Normed.Group.Tannery

namespace Erdos137.Shift
open Real Filter Finset
open scoped ArithmeticFunction Topology
noncomputable section

def logCosPrimitive (x : ℝ) :=
  ∑' k : ℕ, log k / (2*π^2*k^2) * (cos (k*(2*π)*x)-1)

def sawTerm (A B a b : ℝ) (n : ℕ) :=
  Λ n/n * ∫ t in a..b, saw (n*(A*t+B))

theorem sawTerm_eq {A : ℝ} (hA : A ≠ 0) (B a b : ℝ) (n : ℕ) :
    sawTerm A B a b n = (Λ n/(n:ℝ)^2 * primitiveSaw (n*(A*b+B)) -
      Λ n/(n:ℝ)^2 * primitiveSaw (n*(A*a+B))) / A := by
  by_cases hn : n = 0
  · simp [hn,sawTerm]
  rw [sawTerm,intervalIntegral.integral_comp_mul_add
    (fun t => saw (n*t)) hA B,integral_saw _ _ (Nat.pos_of_ne_zero hn),smul_eq_mul]
  ring

theorem sawTerm_sum {A : ℝ} (hA : A ≠ 0) (B a b : ℝ) :
    HasSum (sawTerm A B a b)
      ((logCosPrimitive (A*b+B) - logCosPrimitive (A*a+B))/A) := by
  have h := ((summable_mangoldt_saw (A*b+B)).hasSum.sub
    (summable_mangoldt_saw (A*a+B)).hasSum).div_const A
  rw [primitiveSaw_fourier,primitiveSaw_fourier] at h
  simpa only [funext (sawTerm_eq hA B a b),logCosPrimitive] using h

theorem sawTerm_abs {A : ℝ} (hA : 0 < A) (B a b : ℝ) (n : ℕ) :
    ‖sawTerm A B a b n‖ ≤ Λ n / (n:ℝ)^2 * (1/(4*A)) := by
  have hp : 0 ≤ Λ n / (n:ℝ)^2 := by positivity
  rw [Real.norm_eq_abs,sawTerm_eq hA.ne',← mul_sub,abs_div,abs_mul,
    abs_of_nonneg hp,abs_of_pos hA]
  have he := (abs_sub _ _).trans (add_le_add
    (primitiveSaw_bound (n*(A*b+B))) (primitiveSaw_bound (n*(A*a+B))))
  rw [show 1/(4*A) = (1/8+1/8)/A by ring,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hA.le) hp

theorem sawTerm_limit {A : ℝ} (hA : 0 < A) (B : ℝ) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun X : ℝ => ∑' n : ℕ, sawTerm A B a (max a (min b (X/n))) n)
      atTop (𝓝 ((logCosPrimitive (A*b+B) - logCosPrimitive (A*a+B))/A)) := by
  rw [← (sawTerm_sum hA.ne' B a b).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence
    (summable_mangoldt_sq.mul_right (1/(4*A))) ?_ ?_
  · intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (b*n)] with X hX
    by_cases hn : n = 0
    · simp [hn,sawTerm]
    · have hh : b ≤ X / n := (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr hX
      rw [min_eq_left hh,max_eq_right hab]
  · exact Eventually.of_forall fun _ _ => sawTerm_abs hA _ _ _ _

theorem sawTerm_finite {A B a b : ℝ} (ha : 0 < a) (X : ℝ) :
    (∑' n : ℕ, sawTerm A B a (max a (min b (X/n))) n) =
      ∑ n ∈ Ioc 0 ⌊X/a⌋₊, sawTerm A B a (max a (min b (X/n))) n := by
  apply tsum_eq_sum
  intro n hn
  by_cases hz : n = 0
  · simp [hz,sawTerm]
  have hh : ⌊X/a⌋₊ < n := lt_of_not_ge (fun h => hn (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hz,h⟩))
  have hx : X/a < n := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hh)
  have h : X/n ≤ a := (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    (by rw [mul_comm]; exact ((div_lt_iff₀ ha).mp hx).le)
  rw [max_eq_left ((min_le_right b _).trans h)]
  simp [sawTerm]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.sawTerm_limit
#print axioms Erdos137.Shift.sawTerm_finite
