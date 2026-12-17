import Erdos137.CellCore
import Erdos137.Full001

namespace Erdos137

theorem cell00 : CellDone 0 0 := by
  intro p hp hi hj
  simp only [corePlans,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact done001
  · exact ((show plan011.j ≠ 0 by decide +kernel) hj).elim
  · exact ((show plan021.j ≠ 0 by decide +kernel) hj).elim
  · exact ((show plan023.j ≠ 0 by decide +kernel) hj).elim
  · exact ((show plan101.i ≠ 0 by decide +kernel) hi).elim
  · exact ((show plan111.i ≠ 0 by decide +kernel) hi).elim
  · exact ((show plan121.i ≠ 0 by decide +kernel) hi).elim
  · exact ((show plan123.i ≠ 0 by decide +kernel) hi).elim
  · exact ((show plan201.i ≠ 0 by decide +kernel) hi).elim
  · exact ((show plan202.i ≠ 0 by decide +kernel) hi).elim
  · exact ((show plan211.i ≠ 0 by decide +kernel) hi).elim
  · exact ((show plan212.i ≠ 0 by decide +kernel) hi).elim
  · exact ((show plan221.i ≠ 0 by decide +kernel) hi).elim
  · exact ((show plan223.i ≠ 0 by decide +kernel) hi).elim
  · exact ((show plan222.i ≠ 0 by decide +kernel) hi).elim
  · exact ((show plan226.i ≠ 0 by decide +kernel) hi).elim

end Erdos137
#print axioms Erdos137.cell00
