import ShiftPairEdge

namespace Erdos137.Shift.Pair
open Real Finset
open scoped ArithmeticFunction
noncomputable section
variable {M j n : ℕ} {A B a X u : ℝ}

def tags (M : ℕ) := Ico 1 (if M=1 then 2 else M)
def profile (M : ℕ) (A B : ℝ) (j : ℕ) (u : ℝ) := (carry (label M j) A B u:ℝ)
def link (M n i j : ℕ) : ℝ :=
  if M=1 then 1 else if M ∣ n then 1/(M-1:ℝ) else if (n*i)%M = j then 1 else 0

lemma tags_prime (hM : M.Prime) : tags M = Ico 1 M := by simp [tags,hM.ne_one]
@[simp] lemma tags_one : tags 1 = {1} := by decide
@[simp] lemma profile_one (A B u : ℝ) : profile 1 A B 1 u = (carry 0 A B u:ℝ) := by
  simp [profile,label]

theorem valid (hM : M=1 ∨ M.Prime) (hj : j ∈ tags M) :
    (M = 1 ∧ j = 1) ∨ (M.Prime ∧ j < M) := by
  rcases hM with h|h
  · rw [h,tags_one,mem_singleton] at hj
    exact Or.inl ⟨h,hj⟩
  · rw [tags_prime h] at hj
    exact Or.inr ⟨h,(mem_Ico.mp hj).2⟩

def slot (hM : M=1 ∨ M.Prime) (j : ↥(tags M)) : Slot where
  M := M
  j := j.val
  lo := (mem_Ico.mp j.property).1
  valid := valid hM j.property

theorem profile_zero (hj : j ∈ tags M) (hb : 0 < B) (ha : B < A) (hu : 0 < u)
    (hs : M*A*u < 1) : profile M A B j u = 0 := by
  have hm : j ≤ M := by
    by_cases h : M=1
    · rw [h,tags_one,mem_singleton] at hj
      omega
    · simp [tags,h] at hj
      omega
  have hj' := (mem_Ico.mp hj).1
  have hm' : (0:ℝ) < M := by exact_mod_cast hj'.trans hm
  have hp := hb.trans ha
  have hc := sub_pos.mpr ha
  have ht : A*u < (j:ℝ)/M := by
    rw [lt_div_iff₀ hm']
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj'
    linarith
  have hq : (j:ℝ)/M ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast hm)
  have hl : 0 ≤ label M j := sub_nonneg.mpr hq
  have hw : B*u < A*u := mul_lt_mul_of_pos_right ha hu
  have hz : (A-B)*u < 1 := by rw [sub_mul]; linarith [mul_pos hb hu]
  unfold profile carry
  rw [Int.floor_eq_zero_iff.mpr (show A*u+label M j ∈ Set.Ico (0:ℝ) 1 from
      ⟨by positivity,by unfold label; linarith⟩),
    Int.floor_eq_zero_iff.mpr (show B*u+label M j ∈ Set.Ico (0:ℝ) 1 from
      ⟨by positivity,by unfold label; linarith⟩),
    Int.floor_eq_zero_iff.mpr (show (A-B)*u ∈ Set.Ico (0:ℝ) 1 from ⟨by positivity,hz⟩)]
  norm_num

theorem profile_test (hj : j ∈ tags M) (hb : 0 < B) (ha : B < A)
    (hs : M*A*a ≤ 1) (X : ℝ) : Test a X (profile M A B j) := by
  refine ⟨carry_measurable _ _ _,fun u hu hx => profile_zero hj hb ha hu ?_,⟨1,?_⟩⟩
  · have hp := hb.trans ha
    have hm : 0 < M := by
      by_contra! h; simp [show M=0 by omega,tags] at hj
    exact (mul_lt_mul_of_pos_left hx (by positivity)).trans_le hs
  · intro u _ _
    unfold profile
    rcases binary (label M j) A B u with h|h <;> rw [h] <;> norm_num

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.profile_test
