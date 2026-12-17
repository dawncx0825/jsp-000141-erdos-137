import Erdos137.ThreeCore
import Erdos137.Full023
import Erdos137.Full123
import Erdos137.Full223
import Erdos137.Full226
import Erdos137.HeightCoeffs
import Erdos137.SquareTable

namespace Erdos137

theorem threePlans : Threes := by
  intro p hp h3
  simp only [corePlans,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ((show ¬ 3 ∣ plan001.e by decide +kernel) h3).elim
  · exact ((show ¬ 3 ∣ plan011.e by decide +kernel) h3).elim
  · exact ((show ¬ 3 ∣ plan021.e by decide +kernel) h3).elim
  · exact done023
  · exact ((show ¬ 3 ∣ plan101.e by decide +kernel) h3).elim
  · exact ((show ¬ 3 ∣ plan111.e by decide +kernel) h3).elim
  · exact ((show ¬ 3 ∣ plan121.e by decide +kernel) h3).elim
  · exact done123
  · exact ((show ¬ 3 ∣ plan201.e by decide +kernel) h3).elim
  · exact ((show ¬ 3 ∣ plan202.e by decide +kernel) h3).elim
  · exact ((show ¬ 3 ∣ plan211.e by decide +kernel) h3).elim
  · exact ((show ¬ 3 ∣ plan212.e by decide +kernel) h3).elim
  · exact ((show ¬ 3 ∣ plan221.e by decide +kernel) h3).elim
  · exact done223
  · exact ((show ¬ 3 ∣ plan222.e by decide +kernel) h3).elim
  · exact done226

/-- This part of the small-centre computation is independent of any height input. -/
theorem oddThree (a : ℕ) (ha : 1 ≤ a) (h : Restricted a)
    (hu : a+1 ≤ 2^44) (h3 : 3 ≤ (a+1).factorization 3) :
    (a+1).factorization 3 % 2 = 0 := by
  by_contra he
  exact lowThree threePlans a ha h hu h3 (by omega)

set_option exponentiation.threshold 700 in
theorem oddThreeOfHeight (hh : HeightInput) (a : ℕ) (ha : 1 ≤ a) (h : Restricted a)
    (h3 : 3 ≤ (a+1).factorization 3) : (a+1).factorization 3 % 2 = 0 := by
  apply oddThree a ha h _ h3
  by_contra! hbig
  have hw := weightedCenter hh a ha h 1 (by decide) (by decide) (by simp) hbig.le
  have hc : cap ((a+1).factorization 2) ((a+1).factorization 3) ≤ 421 := by
    unfold cap
    split_ifs <;> omega
  rw [one_pow, mul_one, ← pow_mul] at hw
  have hlow := Nat.pow_le_pow_left hbig.le (2*5)
  exact (by decide : ¬((2:ℕ)^44)^(2*5) ≤ 2^421)
    (hlow.trans (hw.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hc)))

theorem ofOtherPlans (h : MixedInput) (r : OtherPlans) : Classification :=
  classifyCore (heightInput_of_mixed h) (coreRowsOfPlans (allOfTwo threePlans r)) squareDone

end Erdos137
#print axioms Erdos137.threePlans
#print axioms Erdos137.oddThree
#print axioms Erdos137.oddThreeOfHeight
#print axioms Erdos137.ofOtherPlans
