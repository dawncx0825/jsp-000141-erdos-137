import UpChebPriceEnd
import UpChebPriceStages
namespace Erdos137.Up
open NumberField Module Filter Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band
open Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

open Erdos364.Relative
set_option maxHeartbeats 4000000 in
theorem charges_of_route (h : StageRoute) : ChargeRoute := by
  intro F K _ _ _ _ _ _ _ _ _ r hr hF a q i s hs hf stable X hX ε hε c _ E _ _ _ _ _ _ _ _ ζ hζ hg instClusters u y C act k b
    z Z w hk hn hz hdz hlz hw p Q hQ t ht n S P V W
  have hc := h hr hF a q i s hs hf stable X hX ε hε c ζ hζ hg k b z Z w hk hn hz hdz hlz hw p Q hQ t ht P
  exact charges_of_stages hr hF a q i hζ c.prime c.far hg c.unramified hQ.display hw ht.le hX P
    hf s S.leaf hc

end
end Erdos137.Up

namespace Erdos137
open Finset
theorem negative_of_stages (h : Up.StageRoute) :
    ¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Powerful (∏ x ∈ Ioc n (n+k), x) :=
  negative_of_charges (Up.charges_of_route h)

end Erdos137
#print axioms Erdos137.Up.charges_of_route
#print axioms Erdos137.negative_of_stages
