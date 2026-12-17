import ShiftOrbit
import ShiftPairMoved

namespace Erdos137.Shift.Band
open Erdos137.Relative Real Finset Pair
noncomputable section

variable {M X : ℕ} (hm : M.Prime)

def firstSlope (M : ℕ) (s : Cell X) := 1/((M:ℝ)*left s)
def lastSlope (M : ℕ) (s : Cell X) := 1/((M:ℝ)*right s)

include hm in
lemma slope_info (s : Cell X) : 0 < lastSlope M s ∧ lastSlope M s ≤ firstSlope M s ∧
    M * firstSlope M s * 1 ≤ 1 := by
  have h := bounds s
  have hp := zero_lt_one.trans_le h.1
  have hq := hp.trans_le h.2.1
  have hM : (0:ℝ) < M := by exact_mod_cast hm.pos
  unfold firstSlope lastSlope
  refine ⟨by positivity,one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left h.2.1 hM.le),?_⟩
  rw [mul_one,mul_one_div,div_le_one (by positivity)]
  exact le_mul_of_one_le_right hM.le h.1

def unitProfile (h : (ZMod M)ˣ) (z : Bool × Cell X) :=
  move (turnBy h z.1) (profile M (firstSlope M z.2) (lastSlope M z.2))

def prescribe (h : (ZMod M)ˣ) (f : Bool × Cell X → ℕ) (j : ℕ) (u : ℝ) :=
  ∑ z, f z * unitProfile h z j u

theorem bit_real (hx : (X:ℝ) < M-1) (h : (ZMod M)ˣ) (z : Bool × Cell X)
    (i : (ZMod M)ˣ) (u : ℝ) :
    ((orbit hm hx h).bit z i u:ℝ) = unitProfile h z (tag hm i).val u := by
  rw [Rule.bit,atom,orbit_num,unitProfile,move,profile,firstSlope,lastSlope]
  generalize label M _ = t
  rcases binary t (1/((M:ℝ)*left z.2)) (1/((M:ℝ)*right z.2)) u with e|e <;>
    rw [e] <;> simp

theorem prescribe_eq (hx : (X:ℝ) < M-1) (h : (ZMod M)ˣ) (f : Bool × Cell X → ℕ)
    (i : (ZMod M)ˣ) (u Y : ℝ) :
    ((orbit hm hx h).extend Y f (i,u):ℝ) =
      if u < Y then prescribe h f (tag hm i).val u else 0 := by
  unfold Rule.extend Rule.value prescribe
  simp only
  split
  · rw [Nat.cast_sum]
    exact sum_congr rfl fun _ _ => by rw [Nat.cast_mul,bit_real]
  exact Nat.cast_zero

theorem empty_cell {s : Cell X} (he : left s = right s) (h : (ZMod M)ˣ) (b : Bool)
    (j : ℕ) (u : ℝ) : unitProfile h (b,s) j u = 0 := by
  simp [unitProfile,firstSlope,lastSlope,he,move,profile,carry]

structure Probe (M : ℕ) where
  J : ℕ → JumpTest
  bound : ∀ j ∈ tags M, ∃ K, ∀ u, 0 < u → |(J j).eval u| ≤ K
  zero : ∀ j ∈ tags M, ∀ u, 0 < u → u < 1 → (J j).eval u = 0

def unitFee (h : (ZMod M)ˣ) (z : Bool × Cell X) (T : Probe M) (Y : ℝ) :=
  if left z.2 < right z.2 then
    moved hm (turnBy h z.1) 1 (firstSlope M z.2) (lastSlope M z.2) T.J Y else 0

theorem unitFee_balanced (h : (ZMod M)ˣ) (z : Bool × Cell X) (T : Probe M) :
    Balanced (unitFee hm h z T) := by
  unfold unitFee
  by_cases he : left z.2 < right z.2
  · simp only [ite_eq_left he]
    have ht := slope_info hm z.2
    have hp : (0:ℝ) < M := by exact_mod_cast hm.pos
    have hl := zero_lt_one.trans_le (bounds z.2).1
    exact balanced_moved hm _ one_pos ht.2.2 ht.1
      (one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left he hp)) _ T.bound T.zero
  simp only [ite_eq_right he]
  exact Balanced.of_tendsto tendsto_const_nhds

def bill (h : (ZMod M)ˣ) (f : Bool × Cell X → ℕ) (T : Probe M) (Y : ℝ) :=
  ∑ z, f z * unitFee hm h z T Y

theorem bill_balanced (h : (ZMod M)ˣ) (f : Bool × Cell X → ℕ) (T : Probe M) :
    Balanced (bill hm h f T) :=
  Balanced.sum univ (fun z Y => f z * unitFee hm h z T Y)
    (fun z _ => (unitFee_balanced hm h z T).mul _)

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.prescribe_eq
#print axioms Erdos137.Shift.Band.bill_balanced
