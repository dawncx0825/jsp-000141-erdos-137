import ScalarTags
import ScalarCombined

/- The dispersion and residual energies of the actual input and
output lists used by the circuits, with no abstract cost inequality. -/
namespace Erdos137.Scalar.Sink
open Finset
noncomputable section
variable {A T S J X : Type} {atom : A → T → ℝ} [Fintype J] [Fintype S]

namespace Book
variable (P : Book atom J S)

def packets (Z m : ℕ) (xs : List (Tag J S)) (t : T) :=
  (xs.map (fun p => P.dispersion Z m p.1 p.2 t)).sum

def rows (xs : List (Tag J S)) (t : T) :=
  (xs.map (fun p => P.W p.1 p.2 t)).sum

private theorem range_sum (k : ℕ) (f : ℕ → ℝ) :
    ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

theorem phase_sum (R : Phase S J X) (Z m w k : ℕ) (t : T) :
    P.packets Z m (R.inTags w k) t + P.rows (R.outTags w k) t =
      P.phase R Z m w k t := by
  simp only [packets,rows,Phase.inTags,Phase.outTags,List.map_map,range_sum,
    Function.comp_apply,phase,Finset.sum_add_distrib]

theorem flow_sum (R : Flow S J X) (Z m w k : ℕ) (t : T) :
    P.packets Z m (R.inList w k) t + P.rows (R.outList w k) t =
      P.two R Z m w k t + P.W R.base 0 t := by
  rw [two,← P.phase_sum,← P.phase_sum]
  simp only [packets,rows,Flow.inList,Flow.outList,List.map_append,List.sum_append,
    List.map_singleton,List.sum_singleton]
  ring

def actual (R D : Request S J X) (m w k : ℕ) (t : T) :=
  P.packets R.Z m (R.inList w k) t + P.rows (R.outList w k) t +
  P.packets D.Z m (D.sink.inList w k) t + P.rows (D.sink.outList w k) t

theorem actual_bill (R D : Request S J X) (m w k : ℕ) : P.actual R D m w k =
    P.bill R D m w k := by
  funext t
  have h1 := P.flow_sum R.first R.Z m w k t
  have h2 := P.flow_sum R.second R.Z m w k t
  have h3 := P.flow_sum D.sink D.Z m w k t
  rw [show R.first.base = R.H from rfl] at h1
  rw [show R.second.base = R.L from rfl] at h2
  rw [show D.sink.base = 0 from rfl] at h3
  simp only [actual,packets,rows,Request.inList,Request.outList,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bill,headCost] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

theorem actual_signed (R D : Request S J X) (m w k : ℕ) :
    ∃ (s : Finset A) (b : A → ℝ), ∀ t, P.actual R D m w k t =
      P.coreBill R D w k + ∑ i ∈ s, b i * atom i t := by
  rw [P.actual_bill]
  exact (P.bill_charge R D m w k).repr

end Book
end
end Erdos137.Scalar.Sink
