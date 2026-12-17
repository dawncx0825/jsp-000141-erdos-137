import Erdos137.PlanJoin
import Erdos137.Cube226
import Erdos137.Direct226

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done226 : plan226.Done := by
  refine planFromRows plan226 ?_ Direct.done226 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan226.splits = [⟨0,1,285386,26007⟩,⟨1,2,25525,26007⟩,⟨2,3,15409,26007⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl
  · exact Cube.cube226_0
  · exact Cube.cube226_1
  · exact Cube.cube226_2

theorem small226 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 216*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (63 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 2 2 t (216*t^3*x^2)) : RowResult (216*t^3*x^2) :=
  planRow done226 plan226_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done226
#print axioms Erdos137.small226
