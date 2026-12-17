import PriceWireNetwork
import PriceRightWire
namespace Erdos137.Price.Vol
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Sink Finset
open scoped Classical
noncomputable section
variable {E I J X K : Type} [Field E] [LinearOrder I] [Fintype I] [Fintype K] [DecidableEq K]
    {S : I → Type} {C : I → Type} {T D : ∀ i, Request (S i) (C i) X} {w k : ℕ}
    (L : ∀ i, Lane E (T i) (D i) w k) (s : ∀ i, S i ⊕ X) (h : ℕ)
    (M : Matrix I (K ⊕ I) E)

def expanded := net (fun i => leftGate (L i) (s i) h) (fun i => leftPort (L i) (s i) h)
    (fun i => rightGate (L i) (s i) h) (fun i => rightPort (L i) (s i) h) M

set_option maxHeartbeats 800000 in
theorem expanded_vol {z : E}
    (hm : Vol (M.submatrix (fun i : {i // h ≤ (T i).sink.inlet (s i)} => i.val)
      (incMain (fun i => h ≤ (D i).sink.inlet (s i)) K)) z) :
    Vol (expanded L s h M) z := by
  refine net_vol (fun i => h ≤ (T i).sink.inlet (s i)) (fun i => h ≤ (D i).sink.inlet (s i))
    _ _ _ _ M (fun i => left_vol (L i) (s i) h) (fun i => right_vol (L i) (s i) h) hm

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.expanded_vol
