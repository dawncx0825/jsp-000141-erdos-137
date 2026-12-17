import Erdos137.PlanJoin
import Erdos137.Cube202
import Erdos137.Direct202

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done202 : plan202.Done := by
  refine planFromRows plan202 ?_ Direct.done202 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan202.splits = [⟨0,1,18615486,140479⟩,⟨1,2,497957,62824⟩,⟨2,3,233562,53096⟩,⟨3,4,84477,42356⟩,⟨4,5,58009,38961⟩,⟨5,6,31722,34071⟩,⟨6,7,24698,32227⟩,⟨7,8,16068,29290⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cube.cube202_0
  · exact Cube.cube202_1
  · exact Cube.cube202_2
  · exact Cube.cube202_3
  · exact Cube.cube202_4
  · exact Cube.cube202_5
  · exact Cube.cube202_6
  · exact Cube.cube202_7

theorem small202 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 8*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (54 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 2 0 t (8*t^3*x^2)) : RowResult (8*t^3*x^2) :=
  planRow done202 plan202_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done202
#print axioms Erdos137.small202
