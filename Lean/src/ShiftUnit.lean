import ShiftCoreProbe
import ShiftPairCarry

namespace Erdos137.Shift.Band
open Erdos137.Relative Real Finset Pair
noncomputable section
variable {M X : ℕ} (hm : M.Prime)

def emptyTest : JumpTest :=
  JumpTest.ofFinite (fun _ : Fin 0 => 1) (fun _ => 0) (fun _ => one_pos)

@[simp] lemma emptyTest_eval (u : ℝ) : emptyTest.eval u = 0 := by
  simp [emptyTest,JumpTest.ofFinite_eval]

lemma slopes {s : Cell X} (he : left s < right s) (hm : M.Prime) :
    lastSlope M s < firstSlope M s := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm.pos
  have hl := zero_lt_one.trans_le (bounds s).1
  exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left he hp)

def unitTest (h : (ZMod M)ˣ) (z : Bool × Cell X) (j : ℕ) : JumpTest :=
  if he : left z.2 < right z.2 then
    family hm (turnBy h z.1) (slope_info hm z.2).1 (slopes he hm) j
  else emptyTest

theorem unitTest_eval (h : (ZMod M)ˣ) (z : Bool × Cell X) {j : ℕ}
    (hj : j ∈ tags M) {u : ℝ} (hu : 0 ≤ u) :
    (unitTest hm h z j).eval u = unitProfile h z j u := by
  unfold unitTest
  split
  next he => exact family_eval hm _ _ _ hj hu
  next he =>
    rw [emptyTest_eval]
    exact (empty_cell (le_antisymm (bounds z.2).2.1 (not_lt.mp he)) h z.1 j u).symm

lemma unitTest_bound (h : (ZMod M)ˣ) (z : Bool × Cell X) {j : ℕ}
    (hj : j ∈ tags M) {u : ℝ} (hu : 0 < u) :
    |(unitTest hm h z j).eval u| ≤ 1 := by
  rw [unitTest_eval hm h z hj hu.le,unitProfile,move,profile]
  generalize label M _ = t
  rcases binary t (firstSlope M z.2) (lastSlope M z.2) u with e|e <;> simp [e]

theorem unitTest_zero (h : (ZMod M)ˣ) (z : Bool × Cell X) {j : ℕ}
    (hj : j ∈ tags M) {u : ℝ} (hu : 0 < u) (hh : u < 1) : (unitTest hm h z j).eval u = 0 := by
  unfold unitTest
  split
  next he => exact family_zero hm _ _ _ (slope_info hm z.2).2.2 j hj u hu hh
  exact emptyTest_eval _

def unitProbe (h : (ZMod M)ˣ) (z : Bool × Cell X) : Probe M where
  J := unitTest hm h z
  bound j hj := ⟨1,fun _ hu => unitTest_bound hm h z hj hu⟩
  zero _ hj _ hu hh := unitTest_zero hm h z hj hu hh

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.unitTest_eval
#print axioms Erdos137.Shift.Band.unitTest_zero
