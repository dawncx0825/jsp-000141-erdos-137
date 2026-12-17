import Erdos137.PlanJoin
import Erdos137.Cube101
import Erdos137.Direct101

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done101 : plan101.Done := by
  refine planFromRows plan101 ?_ Direct.done101 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan101.splits = [⟨0,1,1368549052,1553043⟩,⟨1,2,36608156,694542⟩,⟨2,3,17170770,586995⟩,⟨3,4,6210503,468260⟩,⟨4,5,4264693,430736⟩,⟨5,6,2332116,376668⟩,⟨6,7,1815786,356292⟩,⟨7,8,1181334,323831⟩,⟨8,9,979253,310608⟩,⟨9,10,701237,288392⟩,⟨10,11,603526,278934⟩,⟨11,12,459311,262512⟩,⟨12,13,405327,255318⟩,⟨13,14,321733,242544⟩,⟨14,15,289038,236836⟩,⟨15,16,236613,226534⟩,⟨16,17,215436,221863⟩,⟨17,18,180567,213326⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cube.cube101_0
  · exact Cube.cube101_1
  · exact Cube.cube101_2
  · exact Cube.cube101_3
  · exact Cube.cube101_4
  · exact Cube.cube101_5
  · exact Cube.cube101_6
  · exact Cube.cube101_7
  · exact Cube.cube101_8
  · exact Cube.cube101_9
  · exact Cube.cube101_10
  · exact Cube.cube101_11
  · exact Cube.cube101_12
  · exact Cube.cube101_13
  · exact Cube.cube101_14
  · exact Cube.cube101_15
  · exact Cube.cube101_16
  · exact Cube.cube101_17

theorem small101 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 2*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (34 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 1 0 t (2*t^3*x^2)) : RowResult (2*t^3*x^2) :=
  planRow done101 plan101_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done101
#print axioms Erdos137.small101
