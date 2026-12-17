import Erdos137.PlanJoin
import Erdos137.Cube023
import Erdos137.Direct023

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done023 : plan023.Done := by
  refine planFromRows plan023 ?_ Direct.done023 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan023.splits = [⟨0,1,807194,26007⟩,⟨1,2,72197,26007⟩,⟨2,3,43584,26007⟩,⟨3,4,22125,26007⟩,⟨4,5,17221,26007⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact Cube.cube023_0
  · exact Cube.cube023_1
  · exact Cube.cube023_2
  · exact Cube.cube023_3
  · exact Cube.cube023_4

theorem small023 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 27*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (42 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 0 2 t (27*t^3*x^2)) : RowResult (27*t^3*x^2) :=
  planRow done023 plan023_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done023
#print axioms Erdos137.small023
