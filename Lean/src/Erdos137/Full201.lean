import Erdos137.PlanJoin
import Erdos137.Cube201
import Erdos137.Direct201

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done201 : plan201.Done := by
  refine planFromRows plan201 ?_ Direct.done201 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan201.splits = [⟨1,2,1408435,62824⟩,⟨2,3,660615,53096⟩,⟨3,4,238938,42356⟩,⟨4,5,164076,38961⟩,⟨5,6,89724,34071⟩,⟨6,7,69859,32228⟩,⟨7,8,45449,29291⟩,⟨8,9,37675,28095⟩,⟨9,10,26978,26085⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cube.cube201_1
  · exact Cube.cube201_2
  · exact Cube.cube201_3
  · exact Cube.cube201_4
  · exact Cube.cube201_5
  · exact Cube.cube201_6
  · exact Cube.cube201_7
  · exact Cube.cube201_8
  · exact Cube.cube201_9

theorem small201 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 1*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (20 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 2 0 t (1*t^3*x^2)) : RowResult (1*t^3*x^2) :=
  planRow done201 plan201_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done201
#print axioms Erdos137.small201
