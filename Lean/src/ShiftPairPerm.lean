import ShiftPairTags
import Mathlib.Data.ZMod.Basic

namespace Erdos137.Shift.Pair
open Finset
noncomputable section
variable {M : ℕ}

theorem tag_bounds (hM : M.Prime) (j : ↥(tags M)) : 1 ≤ j.val ∧ j.val < M := by
  have h : ∀ i ∈ tags M, 1 ≤ i ∧ i < M := by
    rw [tags_prime hM]
    exact fun _ hi => mem_Ico.mp hi
  exact h _ j.property

theorem tag_ext (hM : M.Prime) {i j : ↥(tags M)} (h : (i.val:ZMod M) = j.val) : i = j := by
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (tag_bounds hM i).2,ZMod.val_natCast_of_lt (tag_bounds hM j).2] at he
  exact Subtype.ext he

def turn (hM : M.Prime) (c : (ZMod M)ˣ) (j : ↥(tags M)) : ↥(tags M) :=
  ⟨((c.val:ZMod M)*j.val).val, by
    let _ : NeZero M := ⟨hM.ne_zero⟩
    have hj : (j.val:ZMod M) ≠ 0 := by
      intro h
      have he := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (tag_bounds hM j).2,ZMod.val_zero] at he
      exact (Nat.ne_of_gt (tag_bounds hM j).1) he
    have hh : (c.val:ZMod M)*j.val ≠ 0 := by
      intro h
      apply hj
      simpa [← mul_assoc] using congrArg (fun y : ZMod M => (c⁻¹).val*y) h
    have aux : ∀ k ∈ Ico 1 M, k ∈ tags M := by rw [tags_prime hM]; exact fun _ h => h
    exact aux _ (mem_Ico.mpr
      ⟨Nat.pos_of_ne_zero fun h => hh ((ZMod.val_eq_zero _).mp h),ZMod.val_lt _⟩)⟩

theorem turn_cast (hM : M.Prime) (c : (ZMod M)ˣ) (j : ↥(tags M)) :
    ((turn hM c j).val:ZMod M) = c.val*j.val := by
  let _ : NeZero M := ⟨hM.ne_zero⟩
  exact ZMod.natCast_zmod_val _

def relabel (hM : M.Prime) (c : (ZMod M)ˣ) : Equiv.Perm ↥(tags M) where
  toFun := turn hM c
  invFun := turn hM c⁻¹
  left_inv j := tag_ext hM (by rw [turn_cast,turn_cast,← mul_assoc]; simp)
  right_inv j := tag_ext hM (by rw [turn_cast,turn_cast,← mul_assoc]; simp)

theorem relabel_cast (hM : M.Prime) (c : (ZMod M)ˣ) (j : ↥(tags M)) :
    ((relabel hM c j).val:ZMod M) = c.val*j.val := turn_cast hM c j

theorem relabel_val (hM : M.Prime) (c : (ZMod M)ˣ) (j : ↥(tags M)) :
    (relabel hM c j).val = (c.val.val * j.val)%M := by
  let _ : NeZero M := ⟨hM.ne_zero⟩
  rw [← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,← relabel_cast hM c j,
    ZMod.val_natCast_of_lt (tag_bounds hM _).2]

theorem relabel_mul (hM : M.Prime) (c d : (ZMod M)ˣ) (j : ↥(tags M)) :
    relabel hM (c*d) j = relabel hM c (relabel hM d j) := by
  apply tag_ext hM
  rw [relabel_cast,relabel_cast,relabel_cast,Units.val_mul,mul_assoc]

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.relabel_val
