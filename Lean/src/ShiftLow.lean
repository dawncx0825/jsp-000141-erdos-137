import ShiftLowFormula

namespace Erdos137.Shift
open Real Finset
noncomputable section
variable {M j n : ℕ} {v : ℝ}

theorem rowCount_int (hj : 1 ≤ j) (hm : j ≤ M) (hv : 0 ≤ v) :
    (rowCount M j v:ℝ) = (⌊v+label M j⌋:ℝ) := by
  have hp : (0:ℝ) < M := by exact_mod_cast hj.trans hm
  have hl : 0 ≤ label M j := sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast hm))
  rw [← Int.natCast_floor_eq_floor (add_nonneg hv hl), Int.cast_natCast]
  rfl

theorem rowCount_sum (hM : 1 ≤ M) (hv : 0 ≤ v) :
    (∑ i ∈ Ico 1 M, (rowCount M i v:ℝ)) = baseFloor M v := by
  rw [← floor_sum v hM]
  refine sum_bij (fun i _ => M-i) ?_ ?_ ?_ ?_
  · simp only [mem_Ico]; omega
  · simp only [mem_Ico]; omega
  · intro i hi
    rw [mem_Ico] at hi
    exact ⟨M-i,mem_Ico.mpr (by omega),by omega⟩
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    have hp : (0:ℝ) < M := by exact_mod_cast hM
    rw [rowCount_int hi hi'.le hv,Nat.cast_sub hi'.le,sub_div,div_self hp.ne',label]

theorem lowRam_avg (hM : 1 ≤ M) (hv : 0 ≤ v) (N : ℕ) :
    (∑ k ∈ range N, log M * ((∑ i ∈ Ico 1 M, (rowCount M i (v/(M:ℝ)^(k+1)):ℝ)) /
      (M-1:ℝ))) = lowRam M N v := by
  rw [lowRam,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [rowCount_sum hM (by positivity)]
  ring

theorem lowCount_zero (hj : 1 ≤ j) (hn : M ∣ n) (v : ℝ) : lowCount M j v n = 0 := by
  apply sum_eq_zero
  intro i _
  rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hn i), if_neg (by omega)]

theorem lowCount_label (hj : 1 ≤ j) (hm : j < M) (hn : n.Coprime M) (v : ℝ) :
    ∃ i ∈ Ico 1 M, (n*i)%M = j ∧ lowCount M j v n = (rowCount M i (v/n):ℝ) := by
  obtain ⟨i,hi,he⟩ := Nat.exists_mul_mod_eq_of_coprime j hn (by omega)
  rw [Nat.mod_eq_of_lt hm] at he
  have hi' : i ∈ Ico 1 M := by
    refine mem_Ico.mpr ⟨?_,hi⟩
    by_contra! h
    rw [show i = 0 by omega,mul_zero,Nat.zero_mod] at he
    omega
  refine ⟨i,hi',he,?_⟩
  unfold lowCount
  rw [sum_eq_single_of_mem i hi',if_pos he]
  intro k hk hki
  refine if_neg fun hk' => hki ?_
  have h : k % M = i % M := Nat.ModEq.cancel_left_of_coprime hn.symm
    (show n*k ≡ n*i [MOD M] from hk'.trans he.symm)
  rwa [Nat.mod_eq_of_lt (mem_Ico.mp hk).2,Nat.mod_eq_of_lt hi] at h

end
end Erdos137.Shift
#print axioms Erdos137.Shift.lowRam_avg
#print axioms Erdos137.Shift.lowCount_label
