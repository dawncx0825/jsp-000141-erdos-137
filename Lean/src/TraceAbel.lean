import TraceBounds
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.MellinTransform

namespace Erdos137.Trace
open Finset Real Filter Topology Asymptotics MeasureTheory
noncomputable section

def rawFloor (u : ℝ) : ℂ := (⌊u⌋₊:ℂ)
def rawLog (u : ℝ) : ℂ := (log (⌊u⌋₊.factorial:ℝ) : ℂ)

lemma oneSum (n : ℕ) : (∑ _k ∈ Icc 1 n, (1:ℝ)) = n := by
  simp [Nat.card_Icc]

lemma logSum (n : ℕ) : (∑ k ∈ Icc 1 n, log (k:ℝ)) = log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih,Nat.factorial_succ,Nat.cast_mul,
      log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'),add_comm]

lemma logBig : (fun n : ℕ => ∑ k ∈ Icc 1 n, log (k:ℝ)) =O[atTop] fun n => (n:ℝ)^(2:ℝ) := by
  apply isBigO_of_le
  intro n
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _)]
  have hn : ∀ k ∈ Icc 1 n, 0 ≤ log (k:ℝ) :=
    fun k hk => log_nonneg (by exact_mod_cast (mem_Icc.mp hk).1)
  rw [Real.norm_of_nonneg (sum_nonneg hn)]
  calc
    _ ≤ ∑ _k ∈ Icc 1 n, (n:ℝ) := by
      apply sum_le_sum
      intro k hk
      have hk' : (k:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hk).2
      have hp : 0 < (k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      linarith [log_le_sub_one_of_pos hp]
    _ = _ := by simp [Nat.card_Icc,sq]

theorem floorAbel {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Set.Ioi (1:ℝ), rawFloor t * (t:ℂ)^(-(s+1)) := by
  have hO : (fun n : ℕ => ∑ _k ∈ Icc 1 n, (1:ℝ)) =O[atTop] fun n => (n:ℝ)^(1:ℝ) := by
    simp only [oneSum,rpow_one]
    exact isBigO_refl _ _
  have ht := LSeries_eq_mul_integral_of_nonneg (fun _ => 1) zero_le_one hs hO (fun _ => zero_le_one)
  rw [← LSeries_one_eq_riemannZeta hs]
  simpa [Nat.card_Icc,rawFloor,Pi.one_def] using ht

theorem logAbel {s : ℂ} (hs : 2 < s.re) :
    -deriv riemannZeta s = s * ∫ t in Set.Ioi (1:ℝ), rawLog t * (t:ℂ)^(-(s+1)) := by
  have hn (n : ℕ) : 0 ≤ log (n:ℝ) := by
    by_cases h : n=0
    · simp [h]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have ht := LSeries_eq_mul_integral_of_nonneg (fun n => log (n:ℝ)) (by norm_num : (0:ℝ) ≤ 2) hs logBig hn
  have hf : LSeries 1 =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by linarith : 1 < s.re)] with z hz using LSeries_one_eq_riemannZeta hz
  have hd := LSeries_deriv (f:=1) (s:=s) (by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast (show 1 < s.re by linarith))
  have he : LSeries.logMul 1 = fun n : ℕ => (log n:ℂ) := by
    funext n
    simp only [LSeries.logMul,Pi.one_apply,mul_one,
      Complex.ofReal_log (Nat.cast_nonneg (α:=ℝ) n),Complex.ofReal_natCast]
  rw [← hf.deriv_eq,hd,neg_neg,he,ht]
  simp only [← Complex.ofReal_sum,logSum,rawLog]

end
end Erdos137.Trace
#print axioms Erdos137.Trace.floorAbel
#print axioms Erdos137.Trace.logAbel
