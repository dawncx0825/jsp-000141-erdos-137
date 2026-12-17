import ShiftBilinJumps

namespace Erdos137.Shift.Pair
open Real Finset
noncomputable section
variable {M : ℕ} {a X A B : ℝ}

theorem mirror_tag (hM : M.Prime) (i : ↥(tags M)) :
    (relabel hM (-1) i).val = mirror M i.val := by
  have he : relabel hM 1 i = i := tag_ext hM (by rw [relabel_cast];simp)
  rw [relabel_neg hM 1 i,he,mirror,ite_eq_right hM.ne_one]

theorem opposite_alpha (hM : M.Prime) (c : (ZMod M)ˣ) (i : ↥(tags M)) :
    (slot (Or.inr hM) (relabel hM c (relabel hM (-1) i))).α =
      opp (slot (Or.inr hM) (relabel hM c i)).α := by
  rw [relabel_opposite]
  let j := relabel hM c i
  have hp : (0:ℝ) < M := by exact_mod_cast hM.pos
  have ht : (j.val:ℝ)/M < 1 := (div_lt_one hp).mpr (by exact_mod_cast (tag_bounds hM j).2)
  change ((relabel hM (-1) j).val:ℝ)/M = opp (j.val/M)
  rw [mirror_tag,mirror,ite_eq_right hM.ne_one,Nat.cast_sub (tag_bounds hM j).2.le,sub_div,
    div_self hp.ne',opp,ite_eq_right ht.ne]

theorem kernel_family (hM : M.Prime) (c : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A)
    (ha : 0 < a) (hx : a ≤ X) (hs : M*A*a ≤ 1) (i : ↥(tags M)) (K : ℝ → ℝ → ℝ) (J : JumpTest) :
    kernel a X K (family hM c hb hA i.val) J =
      jumps (slot (Or.inr hM) (relabel hM c i)).α A B X (fun p => J.ends a X (K p⁻¹)) := by
  let j := relabel hM c i
  have hp : (0:ℝ) < M := by exact_mod_cast hM.pos
  have hd : A*a ≤ 1-label M j.val := by
    rw [label,sub_sub_cancel,le_div_iff₀ hp]
    have hi : (1:ℝ) ≤ j.val := by exact_mod_cast (tag_bounds hM j).1
    linarith
  rw [kernel,family,dite_eq_left i.property]
  have he := label_mem hM j
  change (JumpTest.carryTest hb hA he.1 he.2).ends a X (fun x => J.ends a X (K x)) = _
  rw [carry_ends hb hA he.1 he.2 ha hd hx,label,sub_sub_cancel]
  rfl

theorem arch_family (hM : M.Prime) (c : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A)
    (ha : 0 < a) (hx : a ≤ X) (hs : M*A*a ≤ 1) (J : Rows) :
    archForm M a X (family hM c hb hA) J =
      ∑ i ∈ (tags M).attach, (slot (Or.inr hM) (relabel hM c i)).archCost (J i.val) a A B X := by
  rw [archForm,← sum_attach (tags M)]
  refine sum_congr rfl fun i _ => ?_
  rw [← mirror_tag hM i,kernel_family hM c hb hA ha hx hs,
    kernel_family hM c hb hA ha hx hs,opposite_alpha]
  rfl

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.arch_family
