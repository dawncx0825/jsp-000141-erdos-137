import UpIntegral

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Scalar.Sink
open Finset NumberField
open scoped Classical
noncomputable section
variable {S J U : Type} (T D : Request S J U) (w k : ℕ)

def incoming := T.inList w k ++ D.sink.inList w k
def outgoing := T.outList w k ++ D.sink.outList w k

theorem incoming_count : (incoming T D w k).length = 6*k+3 := by
  have he := (T.counts w k).1
  have hg := (D.counts w k).2.2.1
  rw [← T.inputs_eq,List.length_map] at he
  rw [← D.sink.in_eq w k D.Z,List.length_map] at hg
  rw [incoming,List.length_append,he,hg]
  omega

theorem incoming_valid (hz : D.Z = T.Z) :
    ∀ p ∈ incoming T D w k, Valid T.Z p := by
  intro p hp
  rcases List.mem_append.mp hp with ht|hd
  · exact T.source_valid w k p ht
  rw [← hz]
  exact D.sink_valid w k p hd

theorem outgoing_count : (outgoing T D w k).length = 6*k+3 := by
  have he := (T.counts w k).2.1
  have hg := (D.counts w k).2.2.2
  rw [← T.outputs_eq,List.length_map] at he
  rw [← D.sink.out_eq w k,List.length_map] at hg
  rw [outgoing,List.length_append,he,hg]
  omega

theorem actual_eq [Fintype S] [Fintype J] (P : Book err J S) (m : ℕ)
    (hz : D.Z = T.Z) (t : ℝ) :
    P.actual T D m w k t =
    P.packets T.Z m (incoming T D w k) t + P.rows (outgoing T D w k) t := by
  simp only [Book.actual,Book.packets,Book.rows,incoming,outgoing,List.map_append,List.sum_append,hz]
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.incoming_count
#print axioms Erdos137.Up.incoming_valid
#print axioms Erdos137.Up.outgoing_count
#print axioms Erdos137.Up.actual_eq
