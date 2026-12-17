import Erdos137.PlanJoin
import Erdos137.Cube021
import Erdos137.Direct021

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done021 : plan021.Done := by
  refine planFromRows plan021 ?_ Direct.done021 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan021.splits = [⟨1,2,375149,26007⟩,⟨2,3,226471,26007⟩,⟨3,4,114966,26007⟩,⟨4,5,89483,26007⟩,⟨5,6,59839,26007⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact Cube.cube021_1
  · exact Cube.cube021_2
  · exact Cube.cube021_3
  · exact Cube.cube021_4
  · exact Cube.cube021_5

theorem small021 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 1*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (8 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 0 2 t (1*t^3*x^2)) : RowResult (1*t^3*x^2) :=
  planRow done021 plan021_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done021
#print axioms Erdos137.small021
