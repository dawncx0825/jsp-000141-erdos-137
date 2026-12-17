import Erdos137.PlanJoin
import Erdos137.Cube001
import Erdos137.Direct001

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem done001 : plan001.Done := by
  refine planFromRows plan001 ?_ Direct.done001 ?_
  · unfold corePlans
    simp only [List.mem_cons,List.not_mem_nil]
    tauto
  intro b hb
  have h : plan001.splits = [⟨1,2,336413832,2418536⟩,⟨2,3,157792284,2044036⟩,⟨3,4,57071963,1630576⟩,⟨4,5,39190771,1499912⟩,⟨5,6,21431189,1311635⟩,⟨6,7,16686327,1240682⟩,⟨7,8,10855972,1127648⟩,⟨8,9,8998939,1081602⟩,⟨9,10,6444079,1004242⟩,⟨10,11,5546161,971307⟩,⟨11,12,4220882,914120⟩,⟨12,13,3724795,889071⟩,⟨13,14,2956600,844589⟩,⟨14,15,2656148,824713⟩,⟨15,16,2174383,788839⟩,⟨16,17,1979771,772572⟩,⟨17,18,1659341,742847⟩,⟨18,19,1526652,729215⟩,⟨19,20,1303584,704062⟩,⟨20,21,1209384,692424⟩,⟨21,22,1048337,670780⟩,⟨22,23,979237,660693⟩,⟨23,24,859458,641812⟩,⟨24,25,807383,632959⟩,⟨25,26,716064,616299⟩,⟨26,27,675920,608448⟩,⟨27,28,604826,593606⟩,⟨28,29,573276,586581⟩,⟨29,30,516926,573247⟩,⟨30,31,491714,566913⟩,⟨31,32,446352,554849⟩,⟨32,33,425912,549100⟩] := by rfl
  rw [h] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cube.cube001_1
  · exact Cube.cube001_2
  · exact Cube.cube001_3
  · exact Cube.cube001_4
  · exact Cube.cube001_5
  · exact Cube.cube001_6
  · exact Cube.cube001_7
  · exact Cube.cube001_8
  · exact Cube.cube001_9
  · exact Cube.cube001_10
  · exact Cube.cube001_11
  · exact Cube.cube001_12
  · exact Cube.cube001_13
  · exact Cube.cube001_14
  · exact Cube.cube001_15
  · exact Cube.cube001_16
  · exact Cube.cube001_17
  · exact Cube.cube001_18
  · exact Cube.cube001_19
  · exact Cube.cube001_20
  · exact Cube.cube001_21
  · exact Cube.cube001_22
  · exact Cube.cube001_23
  · exact Cube.cube001_24
  · exact Cube.cube001_25
  · exact Cube.cube001_26
  · exact Cube.cube001_27
  · exact Cube.cube001_28
  · exact Cube.cube001_29
  · exact Cube.cube001_30
  · exact Cube.cube001_31
  · exact Cube.cube001_32

theorem small001 (t x : ℕ) (ht : t < 32768) (hc : t.Coprime 6)
    (ha : 1*t^3 ≠ 1) (hx : 1 ≤ x) (hm : (34 : ℕ).testBit (x%6) = true)
    (hw : rowBudget 0 0 t (1*t^3*x^2)) : RowResult (1*t^3*x^2) :=
  planRow done001 plan001_ok t x ht hc ha hx hm hw

end Erdos137
#print axioms Erdos137.done001
#print axioms Erdos137.small001
