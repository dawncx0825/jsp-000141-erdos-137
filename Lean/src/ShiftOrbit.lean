import ShiftRule
import ShiftPairInvariant

namespace Erdos137.Shift.Band
open Erdos137.Relative Real Finset Pair
noncomputable section
variable {M X : ℕ}

def tag (hm : M.Prime) (j : (ZMod M)ˣ) : ↥(tags M) :=
  ⟨j.val.val, by
    let : NeZero M := ⟨hm.ne_zero⟩
    let : Fact (1 < M) := ⟨hm.one_lt⟩
    rw [tags_prime hm]
    exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h => j.ne_zero ((ZMod.val_eq_zero _).mp h)),
      ZMod.val_lt _⟩⟩

lemma tag_one (hm : M.Prime) : (tag hm 1).val = 1 := by
  have ht := tag_bounds hm (tag hm 1)
  have he : ((tag hm 1).val:ZMod M) = ((1:ℕ):ZMod M) := by
    let : NeZero M := ⟨hm.ne_zero⟩
    simp [tag]
  have h := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt ht.2,ZMod.val_natCast_of_lt hm.one_lt] at h

lemma tag_mul (hm : M.Prime) (c j : (ZMod M)ˣ) :
    tag hm (c*j) = relabel hm c (tag hm j) := by
  let : NeZero M := ⟨hm.ne_zero⟩
  apply tag_ext hm
  rw [relabel_cast]
  simp [tag]

lemma tag_neg_one (hm : M.Prime) : (tag hm (-1)).val = M-1 := by
  have h := relabel_neg hm 1 (tag hm 1)
  simpa only [← tag_mul,mul_one,tag_one] using h

def orient (h : (ZMod M)ˣ) (b : Bool) := if b then h else -h

def turnBy (h : (ZMod M)ˣ) (b : Bool) := if b then h⁻¹ else -(h⁻¹)

def orbit (hm : M.Prime) (hx : (X:ℝ) < M-1) (h : (ZMod M)ˣ) :
    Rule X M (ZMod M)ˣ where
  far := hx
  side := orient h
  num b i := (tag hm (turnBy h b * i)).val
  positive _ _ := (tag_bounds hm _).1
  upper _ _ := (tag_bounds hm _).2
  withSide b := by cases b <;> simp [turnBy,orient,tag_one]
  across b c hbc := by cases b <;> cases c <;> simp_all [turnBy,orient,tag_neg_one]

theorem orbit_num (hm : M.Prime) (hx : (X:ℝ) < M-1) (h : (ZMod M)ˣ) (b : Bool)
    (i : (ZMod M)ˣ) :
    (orbit hm hx h).num b i = ((turnBy h b).val.val * (tag hm i).val)%M := by
  change (tag hm _).val = _
  rw [tag_mul,relabel_val]

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.orbit
#print axioms Erdos137.Shift.Band.orbit_num
