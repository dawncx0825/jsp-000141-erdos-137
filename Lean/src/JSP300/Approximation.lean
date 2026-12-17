import JSP300.SplitHeight

namespace Erdos364.Stability
open NumberField Real
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- Weak approximation prescribes the logs up to arbitrary positive tolerance. -/
theorem weak_logs (f : InfinitePlace K → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : K, x ≠ 0 ∧ ∀ v : InfinitePlace K, |log (v x) - f v| < ε := by
  let A := (v : InfinitePlace K) → WithAbs v.1
  let s (v : InfinitePlace K) : Set A :=
    {a | exp (f v-ε) < ‖a v‖} ∩ {a | ‖a v‖ < exp (f v+ε)}
  have ho : IsOpen (⋂ v, s v) := by
    apply isOpen_iInter_of_finite
    intro v
    exact (isOpen_lt continuous_const (continuous_apply v).norm).inter
      (isOpen_lt (continuous_apply v).norm continuous_const)
  have hn : (⋂ v, s v).Nonempty := by
    choose q hlo hhi using fun v => exists_rat_btwn
      (exp_lt_exp.mpr (show f v-ε < f v+ε by linarith))
    refine ⟨fun v => algebraMap K (WithAbs v.1) (q v:K),Set.mem_iInter.mpr ?_⟩
    intro v
    change exp (f v-ε) < v (q v:K) ∧ v (q v:K) < exp (f v+ε)
    have hp := (exp_pos _).trans (hlo v)
    rw [InfinitePlace.map_ratCast,← Rat.norm_cast_real,Real.norm_eq_abs,abs_of_pos hp]
    exact ⟨hlo v,hhi v⟩
  obtain ⟨x,hx⟩ := (InfinitePlace.denseRange_algebraMap_pi K).exists_mem_open ho hn
  have hx' (v : InfinitePlace K) : exp (f v-ε) < v x ∧ v x < exp (f v+ε) :=
    Set.mem_iInter.mp hx v
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hp : x ≠ 0 := InfinitePlace.pos_iff.mp ((exp_pos _).trans (hx' v).1)
  refine ⟨x,hp,fun w => ?_⟩
  have hw : 0 < w x := InfinitePlace.pos_iff.mpr hp
  rw [abs_lt]
  constructor <;> linarith only [(lt_log_iff_exp_lt hw).mpr (hx' w).1,
    (log_lt_iff_lt_exp hw).mpr (hx' w).2]

/-- Clear two denominators together. The common shift in the logs can be
made arbitrarily large by a further rational integer multiple. -/
theorem integral_logs (q : K) (f : InfinitePlace K → ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ (a : K) (L : ℝ), a ≠ 0 ∧ IsIntegral ℤ a ∧ IsIntegral ℤ (a*q) ∧ B < L ∧
      ∀ v : InfinitePlace K, |log (v a) - (L+f v)| < ε := by
  classical
  obtain ⟨x,hx,h⟩ := weak_logs f hε
  obtain ⟨d,hd,hi⟩ := exists_integral_multiples ℤ ℚ ({x,x*q} : Finset K)
  have h1 := hi x (by simp)
  have h2 := hi (x*q) (by simp)
  rw [zsmul_eq_mul] at h1 h2
  obtain ⟨m,hm⟩ := exists_nat_gt (exp (B-log ‖d‖))
  have hm' : 0 < (m:ℝ) := (exp_pos _).trans hm
  have hm0 : (m:K) ≠ 0 := by exact_mod_cast (by exact_mod_cast hm'.ne' : m ≠ 0)
  have hd0 : (d:K) ≠ 0 := by exact_mod_cast hd
  refine ⟨m*(d*x),log m+log ‖d‖,mul_ne_zero hm0 (mul_ne_zero hd0 hx),
    (isIntegral_natCast m).mul h1,?_,?_,?_⟩
  · rw [mul_assoc,mul_assoc]
    exact (isIntegral_natCast m).mul h2
  · linarith [(lt_log_iff_exp_lt hm').mpr hm]
  · intro v
    rw [map_mul,map_mul,InfinitePlace.map_natCast,InfinitePlace.map_intCast,
      log_mul hm'.ne' (mul_ne_zero (norm_ne_zero_iff.mpr hd) (InfinitePlace.pos_iff.mpr hx).ne'),
      log_mul (norm_ne_zero_iff.mpr hd) (InfinitePlace.pos_iff.mpr hx).ne']
    convert h v using 2
    ring

end
end Erdos364.Stability
