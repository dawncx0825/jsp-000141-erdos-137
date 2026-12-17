import ArchFinite
import TraceLimit

namespace Erdos137.Trace
open MeasureTheory Real Filter Topology Finset
noncomputable section

/-- The archimedean term uses only endpoint logarithms, including
the reflection term. Contact uses the exact prime-power convolution. -/
def finiteEnergy (X : ℕ) :=
  archForm (Ico 1 X) lower upper weight +
    (∫ u in (1:ℝ)..X, (carry u:ℝ)/u) * (∫ u in (1:ℝ)..X, (carry u:ℝ)/u^2) -
    (∫ u in (1:ℝ)..X, contact X u)

theorem finiteEnergy_small (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ X : ℕ, L ≤ X ∧ 9 ≤ X ∧ finiteEnergy X < ε := by
  have h : Tendsto (fun m : ℕ => m^8) atTop atTop := tendsto_pow_atTop (by decide)
  obtain ⟨m,hm,he⟩ := ((h.eventually (eventually_ge_atTop (max L 9))).and
    (energy_limit.eventually (gt_mem_nhds hε))).exists
  obtain ⟨hL,h9⟩ := max_le_iff.mp hm
  refine ⟨m^8,hL,h9,?_⟩
  rw [finiteEnergy,← cut_formula (show 1 ≤ m^8 by omega)]
  exact lt_of_le_of_lt (energy_bound h9) he

end
end Erdos137.Trace
#print axioms Erdos137.Trace.finiteEnergy_small
#print axioms Erdos137.Trace.diagonalCost
#print axioms Erdos137.Trace.disjointCost
#print axioms Erdos137.Trace.cut_formula
#print axioms Erdos137.Trace.primeConvolution
#print axioms Erdos137.Trace.carryBand
