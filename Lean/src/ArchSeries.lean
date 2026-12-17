import ArchRay

namespace Erdos137.Trace
open MeasureTheory Real Set Filter Topology
noncomputable section

def logPart (x : ℝ) := x * Real.log x
def evenCost (k : ℕ) (x : ℝ) :=
  x^(2*(k+1)) / ((2*((k:ℝ)+1)) * (2*((k:ℝ)+1)+1))
def costSum (x : ℝ) := 1 + (logPart (1-x) - logPart (1+x))/(2*x)

lemma cost_interior {x : ℝ} (hx : 0 < x) (hl : x < 1) :
    HasSum (fun k => evenCost k x) (costSum x) := by
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one
    (x:=x^2) (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have h2 := Real.hasSum_log_sub_log_of_abs_lt_one (x:=x) (by rwa [abs_of_pos hx])
  let f := fun k : ℕ => (2:ℝ) * (1/(2*k+1)) * x^(2*k+1)
  have h3 : HasSum (fun k => f (k+1)) (log (1+x) - log (1-x) - 2*x) := by
    rw [hasSum_nat_add_iff 1]
    simpa [f] using h2
  have h4 := (h1.div_const 2).sub (h3.div_const (2*x))
  have hev : (fun k => evenCost k x) =
      (fun k : ℕ => ((x^2)^(k+1)/((k:ℝ)+1))/2 - f (k+1)/(2*x)) := by
    funext k
    simp only [evenCost,f,Nat.cast_add,Nat.cast_one,pow_succ x (2*(k+1)),← pow_mul]
    field_simp
    ring
  rw [hev]
  convert h4 using 1
  rw [show 1-x^2=(1-x)*(1+x) by ring,Real.log_mul (by linarith) (by linarith)]
  unfold costSum logPart
  field_simp
  ring

lemma even_majorant {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (k : ℕ) :
    ‖evenCost k x‖ ≤ 1/((k:ℝ)+1)^2 := by
  have h0 := hx.1
  rw [evenCost,Real.norm_of_nonneg (by positivity)]
  have h : x^(2*(k+1)) ≤ 1 := pow_le_one₀ hx.1 hx.2
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])

lemma even_summable : Summable (fun k : ℕ => 1/((k:ℝ)+1)^2) := by
  simpa using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))

lemma even_series {x : ℝ} (hx : 0 < x) (hl : x ≤ 1) :
    HasSum (fun k => evenCost k x) (costSum x) := by
  rcases hl.eq_or_lt with rfl|h
  · have hs : Summable (fun k => evenCost k 1) :=
      Summable.of_norm_bounded even_summable (even_majorant ⟨zero_le_one,le_rfl⟩)
    have hc : ContinuousOn (fun y => ∑' k, evenCost k y) (Icc (0:ℝ) 1) :=
      continuousOn_tsum (fun k => by unfold evenCost; fun_prop) even_summable
        (fun k _ hy => even_majorant hy k)
    have hd : ContinuousAt costSum 1 := by
      have hc' : Continuous logPart := Real.continuous_mul_log
      unfold costSum
      exact continuousAt_const.add (((hc'.comp (continuous_const.sub continuous_id)).continuousAt.sub
        (hc'.comp (continuous_const.add continuous_id)).continuousAt).div
          (continuousAt_const.mul continuousAt_id) (by norm_num))
    have hlim : Tendsto (fun y => ∑' k, evenCost k y) (𝓝[<] 1) (𝓝 (costSum 1)) := by
      apply hd.continuousWithinAt.tendsto.congr'
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with y hy hy0
      exact (cost_interior hy0 hy).tsum_eq.symm
    have hlim' := (hc 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (show 𝓝[<] (1:ℝ) ≤ 𝓝[Icc (0:ℝ) 1] 1 by
        apply nhdsWithin_le_of_mem
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with y hy hy0
        exact ⟨le_of_lt hy0,le_of_lt hy⟩)
    rw [← tendsto_nhds_unique hlim' hlim]
    exact hs.hasSum
  exact cost_interior hx h

end
end Erdos137.Trace
#print axioms Erdos137.Trace.even_series
