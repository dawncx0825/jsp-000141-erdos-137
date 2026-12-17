import ShiftConvolution
import ShiftLowAt

namespace Erdos137.Shift
open Real Finset
open scoped ArithmeticFunction
noncomputable section
variable {M j n : ℕ} {A B u : ℝ}

def lowerSlot (M j n : ℕ) (A B u : ℝ) :=
  if M ∣ n then carryAvg M A B (u/n) else
    ∑ i ∈ Ico 1 M, if (n*i)%M = j then (carry (label M i) A B (u/n):ℝ) else 0

theorem inverse_label (hj : 1 ≤ j) (hm : j < M) (hn : n.Coprime M) :
    ∃ i ∈ Ico 1 M, (n*i)%M = j ∧ ∀ f : ℕ → ℝ,
      (∑ k ∈ Ico 1 M, if (n*k)%M = j then f k else 0) = f i := by
  obtain ⟨i,hi,he,_⟩ := lowCount_label hj hm hn 0
  refine ⟨i,hi,he,fun f => ?_⟩
  rw [sum_eq_single_of_mem i hi,if_pos he]
  intro k hk hki
  refine if_neg fun hk' => hki ?_
  have h : k % M = i % M := Nat.ModEq.cancel_left_of_coprime hn.symm
    (show n*k ≡ n*i [MOD M] from hk'.trans he.symm)
  rwa [Nat.mod_eq_of_lt (mem_Ico.mp hk).2,Nat.mod_eq_of_lt (mem_Ico.mp hi).2] at h

theorem lowerSlot_eq (hM : M.Prime) (hj : 1 ≤ j) (hm : j < M) (hB : 0 < B)
    (hA : B < A) (hu : 0 < u) (n : ℕ) :
    lowerSlot M j n A B u =
      lowAt M j (A*u) n - lowAt M j (B*u) n - (⌊(A-B)*u/n⌋₊:ℝ) := by
  have hp := hB.trans hA
  have hc := sub_pos.mpr hA
  rw [← Int.cast_natCast, Int.natCast_floor_eq_floor (by positivity)]
  unfold lowerSlot lowAt
  split
  next =>
    rw [carryAvg_eq hM,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,sub_div]
  next hn =>
    obtain ⟨i,hi,_,hf⟩ := inverse_label hj hm (hM.coprime_iff_not_dvd.mpr hn).symm
    obtain ⟨hi,hm⟩ := mem_Ico.mp hi
    unfold lowCount
    rw [hf,hf,hf,carry,Int.cast_sub,Int.cast_sub,
      rowCount_int hi hm.le (by positivity),rowCount_int hi hm.le (by positivity)]
    simp only [mul_div_assoc]

theorem lowerRow_sum (hM : M.Prime) (hj : 1 ≤ j) (hm : j < M) (hB : 0 < B)
    (hA : B < A) (hu : 0 < u) :
    lowerRow M j A B u = ∑ n ∈ Ioc 0 ⌊M*(A*u)⌋₊, Λ n * lowerSlot M j n A B u := by
  have hp := hB.trans hA
  have hc : (A-B)*u ≤ M*(A*u) :=
    (mul_le_mul_of_nonneg_right (sub_le_self A hB.le) hu.le).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hM.pos))
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA.le hu.le) (Nat.cast_nonneg M)
  unfold lowerRow
  dsimp only
  rw [← lowAt_sum hM hj hm (mul_pos hp hu).le le_rfl,← lowAt_sum hM hj hm (mul_pos hB hu).le hb,
    ← ordinaryLow_sum hc,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [lowerSlot_eq hM hj hm hB hA hu,mul_sub,mul_sub]

theorem ordinaryLower_sum (hB : 0 < B) (hA : B < A) (hu : 0 < u) :
    ordinaryLower A B u = ∑ n ∈ Ioc 0 ⌊A*u⌋₊, Λ n * (carry 0 A B (u/n):ℝ) := by
  have hp := hB.trans hA
  have hc := sub_pos.mpr hA
  have hb := mul_le_mul_of_nonneg_right hA.le hu.le
  have ht := mul_le_mul_of_nonneg_right (sub_le_self A hB.le) hu.le
  rw [ordinaryLower,← ordinaryLow_sum (le_refl (A*u)),← ordinaryLow_sum hb,← ordinaryLow_sum ht,
    ← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  have he (x : ℝ) (hx : 0 < x) : (⌊x*u/n⌋₊:ℝ) = (⌊x*(u/n)⌋:ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_floor_eq_floor (by positivity),mul_div_assoc]
  rw [he A hp,he B hB,he (A-B) hc,carry,Int.cast_sub,Int.cast_sub,add_zero,add_zero,mul_sub,mul_sub]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.lowerRow_sum
#print axioms Erdos137.Shift.ordinaryLower_sum
