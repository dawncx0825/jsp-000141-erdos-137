import ShiftPairPerm
import ShiftPairMatrix

namespace Erdos137.Shift.Pair
open Finset
noncomputable section
variable {M : ℕ}

theorem relabel_neg (hM : M.Prime) (c : (ZMod M)ˣ) (j : ↥(tags M)) :
    (relabel hM (-c) j).val = M - (relabel hM c j).val := by
  let r := relabel hM c j
  have hr := tag_bounds hM r
  have he : ((relabel hM (-c) j).val:ZMod M) = ((M-r.val:ℕ):ZMod M) := by
    rw [relabel_cast,Nat.cast_sub hr.2.le,ZMod.natCast_self,zero_sub]
    unfold r
    rw [relabel_cast,Units.val_neg,neg_mul]
  have ht := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (tag_bounds hM _).2,ZMod.val_natCast_of_lt
    (show M-r.val < M by omega)] at ht
  exact ht

theorem relabel_opposite (hM : M.Prime) (c : (ZMod M)ˣ) (j : ↥(tags M)) :
    relabel hM c (relabel hM (-1) j) = relabel hM (-1) (relabel hM c j) := by
  rw [← relabel_mul,← relabel_mul,mul_comm]

theorem link_relabel (hM : M.Prime) (c : (ZMod M)ˣ) (n : ℕ) (i j : ↥(tags M)) :
    link M n (relabel hM c i).val (relabel hM c j).val = link M n i.val j.val := by
  have hc (k l : ↥(tags M)) :
      (n*k.val)%M = l.val ↔ (n:ZMod M)*k.val = l.val := by
    rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (tag_bounds hM l).2]
  have he : (n*(relabel hM c i).val)%M = (relabel hM c j).val ↔ (n*i.val)%M = j.val := by
    rw [hc,hc,relabel_cast,relabel_cast,mul_left_comm]
    exact c.isUnit.mul_right_inj
  simp only [link,he]

theorem diagonal_relabel (hM : M.Prime) (c : (ZMod M)ˣ) (i j : ↥(tags M)) :
    diagonal M (relabel hM c i).val (relabel hM c j).val = diagonal M i.val j.val := by
  have he : (relabel hM c i).val = (relabel hM c j).val ↔ i.val = j.val := by
    simp only [Subtype.val_inj,Equiv.apply_eq_iff_eq]
  simp only [diagonal,he]

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.link_relabel
#print axioms Erdos137.Shift.Pair.relabel_neg
