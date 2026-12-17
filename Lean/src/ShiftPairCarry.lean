import ShiftPairMoved

namespace Erdos137.Shift.Pair
open Real Finset
noncomputable section
variable {M : ℕ} {a A B P Q u : ℝ}

theorem label_mem (hM : M.Prime) (j : ↥(tags M)) :
    0 ≤ label M j.val ∧ label M j.val < 1 := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM.pos
  have hj : (0:ℝ) < j.val := by exact_mod_cast (tag_bounds hM j).1
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast (tag_bounds hM j).2.le)),
    sub_lt_self _ (by positivity)⟩

def family (hM : M.Prime) (c : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A) (i : ℕ) : JumpTest :=
  if hi : i ∈ tags M then
    let h := label_mem hM (relabel hM c ⟨i,hi⟩)
    JumpTest.carryTest hb hA h.1 h.2
  else JumpTest.carryTest hb hA (le_refl 0) zero_lt_one

theorem family_eval (hM : M.Prime) (c : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A)
    {i : ℕ} (hi : i ∈ tags M) (hu : 0 ≤ u) :
    (family hM c hb hA i).eval u = move c (profile M A B) i u := by
  have h := move_eq hM c (profile M A B) ⟨i,hi⟩
  change move c (profile M A B) i = _ at h
  rw [family,dif_pos hi,h]
  exact JumpTest.carryTest_eval _ _ _ _ hu

theorem family_bound (hM : M.Prime) (c : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A)
    (i : ℕ) (hi : i ∈ tags M) : ∃ K, ∀ u, 0 < u → |(family hM c hb hA i).eval u| ≤ K := by
  refine ⟨1,fun u hu => ?_⟩
  rw [family_eval hM c hb hA hi hu.le,move,profile]
  rcases binary (label M ((c.val.val*i)%M)) A B u with h|h <;> simp [h]

theorem family_zero (hM : M.Prime) (c : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A)
    (hs : M*A*a ≤ 1) (i : ℕ) (hi : i ∈ tags M) (u : ℝ) (hu : 0 < u) (hz : u < a) :
    (family hM c hb hA i).eval u = 0 := by
  have h := move_eq hM c (profile M A B) ⟨i,hi⟩
  change move c (profile M A B) i = _ at h
  rw [family_eval hM c hb hA hi hu.le,h]
  exact (profile_test (relabel hM c ⟨i,hi⟩).property hb hA hs a).zero u hu hz

theorem balanced_carries (hM : M.Prime) (c d : (ZMod M)ˣ) (ha : 0 < a)
    (hb : 0 < B) (hA : B < A) (hq : 0 < Q) (hP : Q < P)
    (hs : M*A*a ≤ 1) (ht : M*P*a ≤ 1) :
    Balanced (moved hM c a A B (family hM d hq hP)) :=
  balanced_moved hM c ha hs hb hA _ (family_bound hM d hq hP) (family_zero hM d hq hP ht)

theorem sum_family (hM : M.Prime) (c : (ZMod M)ˣ) (hb : 0 < B) (hA : B < A) (hu : 0 ≤ u) :
    (∑ i ∈ tags M, (family hM c hb hA i).eval u) = (M-1:ℝ) * meanCarry M A B u := by
  trans ∑ j ∈ tags M, profile M A B j u
  · refine tags_map hM c fun i => ?_
    rw [family_eval hM c hb hA i.property hu,move_eq hM c _ i]
  have hp : (1:ℝ) < M := by exact_mod_cast hM.one_lt
  have hc : carryAvg M A B u = meanCarry M A B u := by
    have h1 := mul_nonneg (hb.trans hA).le hu
    have h2 := mul_nonneg hb.le hu
    have h3 := mul_nonneg (sub_nonneg.mpr hA.le) hu
    rw [carryAvg_eq hM]
    simp only [meanCarry,batch,avg,ite_eq_right hp.ne',mul_assoc (M:ℝ),baseFloor]
    rw [floor_nat h1,floor_nat h2,floor_nat h3,
      floor_nat (mul_nonneg (Nat.cast_nonneg _) h1),floor_nat (mul_nonneg (Nat.cast_nonneg _) h2)]
    ring
  rw [← hc,tags_prime hM,carryAvg,mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
  rfl

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.balanced_carries
#print axioms Erdos137.Shift.Pair.sum_family
