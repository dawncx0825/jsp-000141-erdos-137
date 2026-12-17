import ShiftPairTags

namespace Erdos137.Shift.Pair
open Real Finset
open scoped ArithmeticFunction
noncomputable section
variable {M i j : ℕ} {A B a X u : ℝ}

def diagonal (M i j : ℕ) := log M * ((if i = j then 1 else 0) - 1/(M-1:ℝ))
def same (M : ℕ) (f : ℕ → ℝ → ℝ) (j : ℕ) (u : ℝ) :=
  ∑ i ∈ tags M, diagonal M i j * f i u

def low (M : ℕ) (f : ℕ → ℝ → ℝ) (j n : ℕ) (u : ℝ) :=
  ∑ i ∈ tags M, link M n i j * f i (u/n)

def high (M : ℕ) (f : ℕ → ℝ → ℝ) (i n : ℕ) (u : ℝ) :=
  ∑ j ∈ tags M, link M n i j * f j (n*u)

theorem same_profile (hM : M.Prime) (hj : j ∈ tags M) (A B u : ℝ) :
    same M (profile M A B) j u = centerRow M j A B u := by
  rw [tags_prime hM] at hj
  simp only [same,tags_prime hM,diagonal,profile,mul_assoc]
  unfold centerRow carryAvg
  rw [← mul_sum]
  simp only [sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',hj,ite_true,← mul_sum]
  ring

theorem low_profile (hM : M.Prime) (j n : ℕ) (A B u : ℝ) :
    low M (profile M A B) j n u = lowerSlot M j n A B u := by
  by_cases h : M ∣ n
  · simp only [low,link,tags_prime hM,hM.ne_one,ite_false,h,ite_true,lowerSlot,profile,
      carryAvg,← mul_sum]
    ring
  · simp only [low,link,tags_prime hM,hM.ne_one,ite_false,h,lowerSlot,profile,ite_mul,
      one_mul,zero_mul]

theorem high_profile (hM : M.Prime) (hi : i ∈ tags M) (n : ℕ) (A B u : ℝ) :
    high M (profile M A B) i n u = upperSlot M i n A B u := by
  by_cases h : M ∣ n
  · simp only [high,link,tags_prime hM,hM.ne_one,ite_false,h,ite_true,upperSlot,profile,
      carryAvg,← mul_sum]
    ring
  · rw [tags_prime hM] at hi
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    have hn : (n*i)%M ∈ Ico 1 M := mem_Ico.mpr
      ⟨Nat.pos_of_ne_zero fun hz => Nat.not_dvd_of_pos_of_lt hi hi'
        ((hM.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz)).resolve_left h),Nat.mod_lt _ hM.pos⟩
    simp only [high,link,tags_prime hM,hM.ne_one,ite_false,h,upperSlot,profile,ite_mul,
      one_mul,zero_mul,sum_ite_eq,hn,ite_true]

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.high_profile
