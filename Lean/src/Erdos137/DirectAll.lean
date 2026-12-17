import Erdos137.CellCore
import Erdos137.Direct001
import Erdos137.Full011
import Erdos137.Full021
import Erdos137.Full023
import Erdos137.Direct101
import Erdos137.Full111
import Erdos137.Full121
import Erdos137.Full123
import Erdos137.Full201
import Erdos137.Full202
import Erdos137.Full211
import Erdos137.Full212
import Erdos137.Full221
import Erdos137.Full223
import Erdos137.Full222
import Erdos137.Full226

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

theorem directComplete : DirectPart := by
  intro p hp
  simp only [corePlans,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Direct.done001
  · exact Direct.done011
  · exact Direct.done021
  · exact Direct.done023
  · exact Direct.done101
  · exact Direct.done111
  · exact Direct.done121
  · exact Direct.done123
  · exact Direct.done201
  · exact Direct.done202
  · exact Direct.done211
  · exact Direct.done212
  · exact Direct.done221
  · exact Direct.done223
  · exact Direct.done222
  · exact Direct.done226

def CubeRows (p : Plan) : Prop :=
  ∀ b ∈ p.splits, CubePart (p.c*(unit6 b.lo)^3) b.R p.mask b.P

theorem lastPlans (h1 : CubeRows plan001) (h2 : CubeRows plan101) : PlanResults := by
  intro p hp
  have ha := directComplete p hp
  have hb := hp
  simp only [corePlans,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact planFromRows _ hb ha h1
  · exact done011
  · exact done021
  · exact done023
  · exact planFromRows _ hb ha h2
  · exact done111
  · exact done121
  · exact done123
  · exact done201
  · exact done202
  · exact done211
  · exact done212
  · exact done221
  · exact done223
  · exact done222
  · exact done226

theorem shortLow (plans : PlanResults) (a k : ℕ)
    (ha : 1 ≤ a) (hk : 3 ≤ k) (hu : k ≤ 12) (hl : a+k ≤ 2^44+2) :
    HasSimple (block a k) := by
  apply (simple_iff _).mpr
  intro h
  obtain ⟨j,hj,hr⟩ := restrictedWindow a k hk hu h
  have hh : HasSimple (block a k) := by
    rcases classifyLow plans (a+j) (by omega) hr (by omega) with hj'|hj'|hj'
    · exact near a k ha hk (by omega)
    · exact near a k ha hk (by omega)
    · exact contains48 a k j hj hj' (by omega)
  exact (simple_iff _).mp hh h

theorem afterCubes (h1 : CubeRows plan001) (h2 : CubeRows plan101)
    (hh : HeightInput) : Classification :=
  classifyCore hh (coreRowsOfPlans (lastPlans h1 h2)) squareDone

end Erdos137
#print axioms Erdos137.directComplete
#print axioms Erdos137.lastPlans
#print axioms Erdos137.shortLow
#print axioms Erdos137.afterCubes
