import UpCorner
import UpOuterEval
import ScalarCoreBudget
import ScalarCoreArch

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift.Band Erdos137.Scalar Erdos137.Scalar.Core Finset
open scoped Classical
noncomputable section

variable {X : ℕ} {G : Type} [Fintype G]

def facet (b : Bool) (d : Cell X → Cell X → ℝ) :=
  ∑ s, ∑ t, d s t * (rect (archK b) s t / 2)

theorem facet_same (d : Cell X → Cell X → ℝ) :
    facet true d = (∑ s, Scalar.Core.diag s * d s s) - ∑ s, ∑ t, Scalar.Core.gap s t * d s t := by
  rw [facet,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [archK,ite_true,same_rect,mul_sub,sum_sub_distrib]
  congr 1
  · simp [mul_ite,mul_comm]
  exact sum_congr rfl fun t _ => mul_comm _ _

theorem facet_opp (d : Cell X → Cell X → ℝ) :
    facet false d = -(∑ s, ∑ t, reflect s t * d s t) := by
  simp only [facet,archK,Bool.false_eq_true,ite_false,reflected_rect,
    mul_neg,sum_neg_distrib,mul_comm]

def spin (p : G → G) (b : Bool) (x : G × Bool) := (if b then x.1 else p x.1,x.2)

def onSlot (x : G × Bool) (s : Cell X) : BandSlot G X := (x.1,x.2,s)

theorem evaluate_facets (p : G → G) (d : BandSlot G X → BandSlot G X → ℝ) :
    (graph p X).evaluate d =
      ∑ b : Bool, ∑ x : G × Bool, facet b
        (fun s t => d (onSlot x s) (onSlot (spin p b x) t)) := by
  simp only [Arch.evaluate,Sink.Envelope.bill,graph,Fintype.sum_prod_type,
    Fintype.sum_bool,facet_same,facet_opp,onSlot,spin,Bool.false_eq_true,ite_false,ite_true,
    sum_neg_distrib,sum_sub_distrib,sum_add_distrib]
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.evaluate_facets
