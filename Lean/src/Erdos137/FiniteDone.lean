import Erdos137.DirectAll
import Erdos137.Cell00
import Erdos137.Cell10

namespace Erdos137
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

theorem plansDone : PlanResults := by
  intro p hp
  simp only [corePlans,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact done001
  · exact done011
  · exact done021
  · exact done023
  · exact done101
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

theorem restricted_low (a : ℕ) (ha : 1 ≤ a) (h : Restricted a) (hu : a+1 ≤ 2^44) :
    a = 1 ∨ a = 2 ∨ a = 48 := classifyLow plansDone a ha h hu

theorem short_low (a k : ℕ) (ha : 1 ≤ a) (hk : 3 ≤ k) (hu : k ≤ 12)
    (hl : a+k ≤ 2^44+2) : HasSimple (block a k) :=
  shortLow plansDone a k ha hk hu hl

theorem classificationOfHeight (h : HeightInput) : Classification :=
  classifyCore h (coreRowsOfPlans plansDone) squareDone

end Erdos137
#print axioms Erdos137.plansDone
#print axioms Erdos137.restricted_low
#print axioms Erdos137.short_low
#print axioms Erdos137.classificationOfHeight
