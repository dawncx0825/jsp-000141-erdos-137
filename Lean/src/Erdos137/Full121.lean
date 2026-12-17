import Erdos137.PlanJoin
import Erdos137.Cube121
import Erdos137.Direct121

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done121 : plan121.Done := by
  refine planFromRows plan121 ?_ Direct.done121 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan121.splits = [⟨0,1,2965820,26007⟩,⟨1,2,265271,26007⟩,⟨2,3,160139,26007⟩,⟨3,4,81293,26007⟩,⟨4,5,63274,26007⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact Cube.cube121_0
  · exact Cube.cube121_1
  · exact Cube.cube121_2
  · exact Cube.cube121_3
  · exact Cube.cube121_4

theorem small121 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 2*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (8 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 1 2 t (2*t^3*x^2)) : RowResult (2*t^3*x^2) :=
  planRow done121 plan121_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done121
#print axioms Erdos137.small121
