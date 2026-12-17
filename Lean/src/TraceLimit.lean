import TraceApprox

namespace Erdos137.Trace
open MeasureTheory Real Set Filter Topology
noncomputable section

theorem band_limit :
    Tendsto (fun m : ℕ => ∫ t in band ((m:ℝ)^12), spectral t) atTop
      (𝓝 (∫ t : ℝ, spectral t)) := by
  have hm : Monotone (fun m : ℕ => band ((m:ℝ)^12)) := by
    intro a b hab t ht
    change |t| ≤ (a:ℝ)^12 at ht
    change |t| ≤ (b:ℝ)^12
    exact ht.trans (pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) _)
  have he : (⋃ m : ℕ, band ((m:ℝ)^12)) = univ := by
    apply eq_univ_of_forall
    intro t
    have h : Tendsto (fun m : ℕ => (m:ℝ)^12) atTop atTop :=
      (tendsto_pow_atTop (by decide : 12 ≠ 0)).comp tendsto_natCast_atTop_atTop
    obtain ⟨m,hm⟩ := (h.eventually (eventually_ge_atTop |t|)).exists
    exact mem_iUnion.mpr ⟨m,hm⟩
  have h := tendsto_setIntegral_of_monotone (fun m : ℕ => band_meas ((m:ℝ)^12)) hm
    spectral_int.integrableOn
  rw [he,setIntegral_univ] at h
  exact h

theorem spectral_limit :
    Tendsto (fun m : ℕ => ∫ t, spectralCut (m^8) t) atTop
      (𝓝 (∫ t : ℝ, spectral t)) := by
  have h : Tendsto (fun m : ℕ => (∫ t, spectralCut (m^8) t) -
      (∫ t in band ((m:ℝ)^12), spectral t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop
      (a:=(451584:ℝ)) tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact approximation_seq hm
  simpa using h.add band_limit

theorem energy_limit :
    Tendsto (fun m : ℕ => (∫ t : ℝ, spectralCut (m^8) t).re -
      (∫ u in (1:ℝ)..((m^8:ℕ):ℝ), density u)) atTop (𝓝 0) := by
  have hd := density_limit.comp (tendsto_pow_atTop (by decide : 8 ≠ 0))
  simpa [Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp
    spectral_limit).sub hd

end
end Erdos137.Trace
#print axioms Erdos137.Trace.energy_limit
#print axioms Erdos137.Trace.spectral_limit
