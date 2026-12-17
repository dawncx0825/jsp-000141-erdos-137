import Erdos137.PlanJoin
import Erdos137.Cube123
import Erdos137.Direct123

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done123 : plan123.Done := by
  refine planFromRows plan123 ?_ Direct.done123 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan123.splits = [⟨0,1,570772,26007⟩,⟨1,2,51051,26007⟩,⟨2,3,30818,26007⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl
  · exact Cube.cube123_0
  · exact Cube.cube123_1
  · exact Cube.cube123_2

theorem small123 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 54*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (42 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 1 2 t (54*t^3*x^2)) : RowResult (54*t^3*x^2) :=
  planRow done123 plan123_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done123
#print axioms Erdos137.small123
