import Erdos137.PlanJoin
import Erdos137.Cube212
import Erdos137.Direct212

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done212 : plan212.Done := by
  refine planFromRows plan212 ?_ Direct.done212 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan212.splits = [⟨0,1,856158,26007⟩,⟨1,2,76577,26007⟩,⟨2,3,46228,26007⟩,⟨3,4,23467,26007⟩,⟨4,5,18265,26007⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact Cube.cube212_0
  · exact Cube.cube212_1
  · exact Cube.cube212_2
  · exact Cube.cube212_3
  · exact Cube.cube212_4

theorem small212 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 24*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (54 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 2 1 t (24*t^3*x^2)) : RowResult (24*t^3*x^2) :=
  planRow done212 plan212_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done212
#print axioms Erdos137.small212
