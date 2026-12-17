import Erdos137.PlanJoin
import Erdos137.Cube011
import Erdos137.Direct011

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done011 : plan011.Done := by
  refine planFromRows plan011 ?_ Direct.done011 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan011.splits = [⟨0,1,368609688,741455⟩,⟨1,2,9860166,331588⟩,⟨2,3,4624834,280243⟩,⟨3,4,1672758,223557⟩,⟨4,5,1148667,205642⟩,⟨5,6,628140,179829⟩,⟨6,7,489070,170101⟩,⟨7,8,318184,154603⟩,⟨8,9,263755,148290⟩,⟨9,10,188873,137684⟩,⟨10,11,162555,133168⟩,⟨11,12,123712,125328⟩,⟨12,13,109172,121894⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cube.cube011_0
  · exact Cube.cube011_1
  · exact Cube.cube011_2
  · exact Cube.cube011_3
  · exact Cube.cube011_4
  · exact Cube.cube011_5
  · exact Cube.cube011_6
  · exact Cube.cube011_7
  · exact Cube.cube011_8
  · exact Cube.cube011_9
  · exact Cube.cube011_10
  · exact Cube.cube011_11
  · exact Cube.cube011_12

theorem small011 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 3*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (34 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 0 1 t (3*t^3*x^2)) : RowResult (3*t^3*x^2) :=
  planRow done011 plan011_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done011
#print axioms Erdos137.small011
