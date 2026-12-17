import Erdos137.PlanJoin
import Erdos137.Cube111
import Erdos137.Direct111

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done111 : plan111.Done := by
  refine planFromRows plan111 ?_ Direct.done111 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan111.splits = [⟨0,1,38745320,208063⟩,⟨1,2,1036422,93048⟩,⟨2,3,486125,78640⟩,⟨3,4,175827,62733⟩,⟨4,5,120738,57706⟩,⟨5,6,66025,50462⟩,⟨6,7,51407,47733⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cube.cube111_0
  · exact Cube.cube111_1
  · exact Cube.cube111_2
  · exact Cube.cube111_3
  · exact Cube.cube111_4
  · exact Cube.cube111_5
  · exact Cube.cube111_6

theorem small111 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 6*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (34 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 1 1 t (6*t^3*x^2)) : RowResult (6*t^3*x^2) :=
  planRow done111 plan111_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done111
#print axioms Erdos137.small111
