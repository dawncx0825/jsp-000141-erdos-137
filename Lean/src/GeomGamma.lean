import GeomGammaTerms
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace Erdos137.Trace
open Complex Filter Topology Finset
noncomputable section

theorem exp_gaussLog {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    exp (∑ k ∈ range n, gaussLog k z) =
      exp ((harmonic n:ℂ)*z) * (n.factorial:ℂ) /
        (∏ k ∈ range n, (z+((k+1:ℕ):ℂ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have ht : z+((n+1:ℕ):ℂ) ≠ 0 := by
      have h := shift_pos n (z:=z) (by linarith)
      intro e
      rw [e,zero_re] at h
      exact lt_irrefl _ h
    rw [sum_range_succ,exp_add,ih,prod_range_succ,gaussLog,exp_add,exp_sub,exp_log ht,
      exp_log hk,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,add_mul,exp_add,
      Nat.factorial_succ,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv_rev,mul_comm z (((n+1:ℕ):ℂ)⁻¹)]
    ring

theorem exp_gauss_partial {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    exp ((∑ k ∈ range n, gaussLog k z) -
      (((harmonic n:ℝ) - Real.log n:ℝ):ℂ)*z - log z) = GammaSeq z n := by
  have h0 : z ≠ 0 := by intro e; simp [e] at hz
  rw [exp_sub,exp_log h0,exp_sub,exp_gaussLog hz,ofReal_sub,ofReal_ratCast,
    natCast_log,sub_mul,exp_sub,GammaSeq,cpow_def_of_ne_zero (by exact_mod_cast hn),
    prod_range_succ',Nat.cast_zero,add_zero]
  have hc := exp_ne_zero ((harmonic n:ℂ)*z)
  rw [div_div_eq_mul_div,div_right_comm _ (exp ((harmonic n:ℂ)*z)) z]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

def gaussLimit (z : ℂ) :=
  (∑' k, gaussLog k z) - (Real.eulerMascheroniConstant:ℂ)*z - log z

theorem gauss_limit {z : ℂ} (hz : 0 < z.re) :
    exp (gaussLimit z) = Gamma z := by
  have h := (gaussLog_series hz).1.hasSum.tendsto_sum_nat
  have ht := ((h.sub ((continuous_ofReal.tendsto _ |>.comp
    Real.tendsto_harmonic_sub_log).mul_const z)).sub_const (log z)).cexp
  refine tendsto_nhds_unique ht ((GammaSeq_tendsto_Gamma z).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (exp_gauss_partial hz hn).symm

theorem digamma_series {z : ℂ} (hz : 0 < z.re) :
    digamma z = (∑' k, psiTerm k z) - (Real.eulerMascheroniConstant:ℂ) - z⁻¹ := by
  have he : Gamma =ᶠ[𝓝 z] fun s => exp (gaussLimit s) := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hz)] with s hs
    exact (gauss_limit hs).symm
  have h₁ : HasDerivAt gaussLimit
      ((∑' k, psiTerm k z) - (Real.eulerMascheroniConstant:ℂ) - z⁻¹) z := by
    have h := ((gaussLog_series hz).2.2.sub
      ((hasDerivAt_id' z).const_mul (Real.eulerMascheroniConstant:ℂ))).sub
        (hasDerivAt_log (Or.inl hz))
    rw [mul_one] at h
    exact h
  rw [digamma_def,logDeriv_apply,he.deriv_eq,he.eq_of_nhds,h₁.cexp.deriv]
  field_simp

end
end Erdos137.Trace
#print axioms Erdos137.Trace.gauss_limit
#print axioms Erdos137.Trace.digamma_series
