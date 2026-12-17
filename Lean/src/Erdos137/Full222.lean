import Erdos137.PlanJoin
import Erdos137.Cube222
import Erdos137.Direct222

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done222 : plan222.Done := by
  refine planFromRows plan222 ?_ Direct.done222 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan222.splits = [⟨0,1,1482910,26007⟩,⟨1,2,132635,26007⟩,⟨2,3,80069,26007⟩,⟨3,4,40646,26007⟩,⟨4,5,31637,26007⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact Cube.cube222_0
  · exact Cube.cube222_1
  · exact Cube.cube222_2
  · exact Cube.cube222_3
  · exact Cube.cube222_4

theorem small222 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 8*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (9 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 2 2 t (8*t^3*x^2)) : RowResult (8*t^3*x^2) :=
  planRow done222 plan222_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done222
#print axioms Erdos137.small222
