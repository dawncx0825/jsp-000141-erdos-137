import UpFacet
import ScalarCharges

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Scalar Erdos137.Scalar.Sink Finset
open scoped Classical
noncomputable section

variable {G L I : Type} [Field L] [Fintype I] [Fintype G] {X : ℕ}
  (C : Family G L I X) (p : G → G) (mate : ∀ i, Bool → C.J i → C.J i)
  (h : ∀ i b j, (C.slice i).label (mate i b j) = spin p b ((C.slice i).label j))

include h in
theorem evaluate_cluster (q : C.Table) :
    (Core.graph p X).evaluate (C.joined q) =
      ∑ i, ∑ b : Bool, ∑ j : C.J i, facet b (fun s t => q i (j,s) (mate i b j,t)) := by
  rw [evaluate_facets]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp C.labels,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [C.agree,← h i b j]
  refine congrArg (facet b) (funext fun s => funext fun t => ?_)
  exact C.joined_apply q i (j,s) (mate i b j,t)

theorem facet_sum (b : Bool) (N : ℕ) (f : ℕ → Cell X → Cell X → ℝ) :
    facet b (fun s t => ∑ i ∈ range N, f i s t) = ∑ i ∈ range N, facet b (f i) := by
  simp only [facet,sum_mul]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext s
    rw [sum_comm]

end
end Erdos137.Up
#print axioms Erdos137.Up.evaluate_cluster
#print axioms Erdos137.Up.facet_sum
