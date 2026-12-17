import GeomRound

/-! Simultaneous approximation, P §A5, with deformations only at
infinity. One denominator works for all archimedean target vectors.
At the selected finite places every target is zero. -/
namespace Erdos137.Relative.Newton
open NumberField Filter Topology Finset Real
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem approx [IsTotallyComplex K] (S : Finset (FinPlace K)) (R : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ V : Finset (FinPlace K), Disjoint S V ∧
      ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, m ≠ 0 ∧
        (∀ v : FinPlace K, v ∉ V → v.abv m = 1) ∧
        (∀ v : FinPlace K, -log (v.abv m) ≤ ε*n) ∧
        ∀ x : InfinitePlace K → ℂ, ∃ z : 𝓞 K,
          (∀ w : InfinitePlace K, ‖w.embedding ((z:K)/m) - x w‖ ≤ exp (-R*n)) ∧
          (∀ v ∈ S, v.abv ((z:K)/m) ≤ exp (-R*n)) := by
  obtain ⟨B,hB,hround⟩ := uniform_round K
  obtain ⟨C,hC,hc⟩ := congruence S R
  obtain ⟨V,hd,hV⟩ := auxiliary S (R + log C + log B) he
  refine ⟨V,hd,?_⟩
  filter_upwards [hV,eventually_ge_atTop (1:ℕ)] with n hn h1
  obtain ⟨m,hm,hlog,hv,hl⟩ := hn
  refine ⟨m,hm,hv,hl,fun x => ?_⟩
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hC' : 0 < (C:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hC
  have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hsmall : (C:ℝ)^n/m*B ≤ exp (-R*n) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) hB'.ne',
      log_div (by positivity) hm'.ne',log_pow]
    have h : (1:ℝ) ≤ n := by exact_mod_cast h1
    linarith only [hlog,mul_le_mul_of_nonneg_right h (log_nonneg hB)]
  obtain ⟨a,ha⟩ := hround (fun w => (m:ℂ)/C^n*x w)
  refine ⟨(C:𝓞 K)^n*a,fun w => ?_,fun v hs => ?_⟩
  · have h : (C:ℂ) ≠ 0 := by exact_mod_cast hC
    have h' : (m:ℂ) ≠ 0 := by exact_mod_cast hm
    simp only [map_div₀,map_mul,map_pow,map_natCast]
    rw [show (C:ℂ)^n*w.embedding a/m-x w =
        (C:ℂ)^n/m*(w.embedding a-(m:ℂ)/C^n*x w) by field_simp]
    rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (ha w) (by positivity)).trans hsmall
  · have hh : v ∉ V := disjoint_left.mp hd hs
    rw [map_div₀,hv v hh,div_one]
    simp only [map_mul,map_pow,map_natCast]
    refine (mul_le_of_le_one_right (by positivity) (v.abv_le_one a)).trans ?_
    rw [mul_comm (-R),exp_nat_mul]
    exact pow_le_pow_left₀ (v.abv.nonneg _) (hc v hs) _

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.approx
