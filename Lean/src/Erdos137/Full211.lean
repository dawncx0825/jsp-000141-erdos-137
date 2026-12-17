import Erdos137.PlanJoin
import Erdos137.Cube211
import Erdos137.Direct211

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done211 : plan211.Done := by
  refine planFromRows plan211 ?_ Direct.done211 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan211.splits = [⟨0,1,2421582,26007⟩,⟨1,2,216592,26007⟩,⟨2,3,130753,26007⟩,⟨3,4,66375,26007⟩,⟨4,5,51663,26007⟩,⟨5,6,34548,26007⟩,⟨6,7,29239,26007⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cube.cube211_0
  · exact Cube.cube211_1
  · exact Cube.cube211_2
  · exact Cube.cube211_3
  · exact Cube.cube211_4
  · exact Cube.cube211_5
  · exact Cube.cube211_6

theorem small211 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 3*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (20 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 2 1 t (3*t^3*x^2)) : RowResult (3*t^3*x^2) :=
  planRow done211 plan211_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done211
#print axioms Erdos137.small211
