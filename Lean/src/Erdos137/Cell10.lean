import Erdos137.CellCore
import Erdos137.Full101

namespace Erdos137

theorem cell10 : CellDone 1 0 := by
  intro p hp hi hj
  simp only [corePlans,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ((show plan001.i ≠ 1 by decide +kernel) hi).elim
  · exact ((show plan011.i ≠ 1 by decide +kernel) hi).elim
  · exact ((show plan021.i ≠ 1 by decide +kernel) hi).elim
  · exact ((show plan023.i ≠ 1 by decide +kernel) hi).elim
  · exact done101
  · exact ((show plan111.j ≠ 0 by decide +kernel) hj).elim
  · exact ((show plan121.j ≠ 0 by decide +kernel) hj).elim
  · exact ((show plan123.j ≠ 0 by decide +kernel) hj).elim
  · exact ((show plan201.i ≠ 1 by decide +kernel) hi).elim
  · exact ((show plan202.i ≠ 1 by decide +kernel) hi).elim
  · exact ((show plan211.i ≠ 1 by decide +kernel) hi).elim
  · exact ((show plan212.i ≠ 1 by decide +kernel) hi).elim
  · exact ((show plan221.i ≠ 1 by decide +kernel) hi).elim
  · exact ((show plan223.i ≠ 1 by decide +kernel) hi).elim
  · exact ((show plan222.i ≠ 1 by decide +kernel) hi).elim
  · exact ((show plan226.i ≠ 1 by decide +kernel) hi).elim

end Erdos137
#print axioms Erdos137.cell10
