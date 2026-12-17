import TraceLimit
import GeomPacket
import GeomMoments

namespace Erdos137.Trace
open Erdos137.Relative Real MeasureTheory Filter Topology
noncomputable section

/-- The common trace is the bounded carry with cutoff X. Its archimedean
form is given here in the critical-line normalization. -/
def profile (X : ℕ) : Scalar.Profile where
  A := (∫ t : ℝ, spectralCut X t).re
  B := ∫ u in (1:ℝ)..X, (carry u:ℝ)/u
  R := ∫ u in (1:ℝ)..X, (carry u:ℝ)/u^2
  Q := ∫ u in (1:ℝ)..X, (carry u:ℝ)^2/u^2
  C := ∫ u in (1:ℝ)..X, contact X u

theorem profile_fits (X : ℕ) : TraceFits X (profile X) := ⟨rfl,rfl⟩

theorem profile_small : TraceSmall profile := by
  intro ε hε
  have h : Tendsto (fun m : ℕ => m^8) atTop atTop := tendsto_pow_atTop (by decide)
  obtain ⟨m,hm,he⟩ := ((h.eventually (eventually_ge_atTop 9)).and
    (energy_limit.eventually (gt_mem_nhds hε))).exists
  refine ⟨m^8,hm,?_⟩
  simp only [Scalar.Profile.energy,profile,zero_div,zero_mul,add_zero,div_one]
  exact (energy_bound hm).trans (le_of_lt he)

theorem height_of_packets (h : PacketInput profile) : HeightInput :=
  heightOfPacket profile_small h

end
end Erdos137.Trace
#print axioms Erdos137.Trace.profile_fits
#print axioms Erdos137.Trace.profile_small
#print axioms Erdos137.Trace.height_of_packets
