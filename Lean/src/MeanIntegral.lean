import MeanExpense
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Erdos137.Shift
open Real Finset MeasureTheory
open scoped ArithmeticFunction Interval
noncomputable section
local notation "γ" => Real.eulerMascheroniConstant

theorem monotone_mangoldtSum : Monotone mangoldtSum := by
  intro a b hab
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2.trans (Nat.floor_mono hab)⟩
  · intro i _ _
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg i)

theorem measurable_mertens : Measurable mertens :=
  (measurable_log.sub monotone_mangoldtSum.measurable).sub measurable_const

theorem mertens_int (a b : ℝ) :
    IntervalIntegrable (fun t => mertens (exp t)) volume a b := by
  simp only [mertens,log_exp]
  exact (continuous_id.intervalIntegrable a b |>.sub
    (monotone_mangoldtSum.comp exp_monotone).intervalIntegrable).sub intervalIntegrable_const

private def term (d : ℕ) (t : ℝ) := (Set.Ici (log d)).indicator (fun _ => Λ d/d) t

private theorem term_integral {T : ℝ} (d : ℕ) (hd : d ∈ Ioc 0 ⌊exp T⌋₊) :
    (∫ t in (0:ℝ)..T, term d t) = Λ d/d*(T-log d) := by
  have hp := (mem_Ioc.mp hd).1
  have h1 := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hp)
  have h2 := (log_le_iff_le_exp (show (0:ℝ) < d by positivity)).mpr
    (Nat.le_floor_iff (exp_pos _).le |>.mp (mem_Ioc.mp hd).2)
  have he : Set.Ici (log d) ∩ Set.Icc (0:ℝ) T = Set.Icc (log d) T := by
    ext t
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h1.trans h.1,h.2⟩⟩
  unfold term
  rw [intervalIntegral.integral_of_le (h1.trans h2),← integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,he,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h2,
    intervalIntegral.integral_const,smul_eq_mul,mul_comm]

private theorem term_sum {t T : ℝ} (ht : t ≤ T) :
    mangoldtSum (exp t) = ∑ d ∈ Ioc 0 ⌊exp T⌋₊, term d t := by
  have he : (Ioc 0 ⌊exp T⌋₊).filter (fun d : ℕ => log d ≤ t) = Ioc 0 ⌊exp t⌋₊ := by
    ext d
    rw [mem_filter,mem_Ioc,mem_Ioc]
    by_cases hp : 0 < d
    · rw [log_le_iff_le_exp (show (0:ℝ) < d by positivity),← Nat.le_floor_iff (exp_pos t).le]
      exact ⟨fun h => ⟨hp,h.2⟩,fun h =>
        ⟨⟨hp,h.2.trans (Nat.floor_mono (exp_le_exp.mpr ht))⟩,h.2⟩⟩
    · simp [hp]
  rw [mangoldtSum,← he,sum_filter]
  rfl

theorem mangoldt_integral {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, mangoldtSum (exp t)) = expense (exp T) := by
  have hi (d : ℕ) (_ : d ∈ Ioc 0 ⌊exp T⌋₊) :
      IntervalIntegrable (term d) volume 0 T := by
    apply Monotone.intervalIntegrable
    intro x y hxy
    simp only [term,Set.indicator,Set.mem_Ici]
    split_ifs with h h' h'
    · exact le_rfl
    · exact False.elim (h' (h.trans hxy))
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    · exact le_rfl
  trans ∫ t in (0:ℝ)..T, ∑ d ∈ Ioc 0 ⌊exp T⌋₊, term d t
  · exact intervalIntegral.integral_congr fun _ ht =>
      term_sum ((Set.uIcc_of_le hT ▸ ht : _ ∈ Set.Icc 0 T).2)
  rw [intervalIntegral.integral_finsetSum hi,expense,log_exp]
  exact sum_congr rfl term_integral

theorem mean_bound {T : ℝ} (hT : 0 ≤ T) :
    |∫ t in (0:ℝ)..T, mertens (exp t)| ≤ 32 := by
  have he := expense_bound (one_le_exp_iff.mpr hT)
  rw [log_exp] at he
  have hi : IntervalIntegrable (fun t => mangoldtSum (exp t)) volume 0 T :=
    (monotone_mangoldtSum.comp exp_monotone).intervalIntegrable
  have hj : IntervalIntegrable (fun t : ℝ => t) volume 0 T := continuous_id.intervalIntegrable ..
  simp only [mertens,log_exp]
  rw [intervalIntegral.integral_sub (hj.sub hi) intervalIntegrable_const,
    intervalIntegral.integral_sub hj hi,integral_id,mangoldt_integral hT,
    intervalIntegral.integral_const,smul_eq_mul]
  convert he using 2
  ring

end
end Erdos137.Shift
#print axioms Erdos137.Shift.mean_bound
