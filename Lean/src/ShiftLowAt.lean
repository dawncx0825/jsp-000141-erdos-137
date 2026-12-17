import ShiftRam

namespace Erdos137.Shift
open Real Finset
open scoped ArithmeticFunction
noncomputable section
variable {M j : ℕ} {v y : ℝ}

def lowAt (M j : ℕ) (v : ℝ) (n : ℕ) :=
  if M ∣ n then baseFloor M (v/n)/(M-1:ℝ) else lowCount M j v n

theorem lowAt_free (hj : 1 ≤ j) (hm : j < M) (hv : 0 ≤ v) (hy : M*v ≤ y) :
    ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n * lowCount M j v n = lowFree M j v := by
  symm
  refine sum_subset (Ioc_subset_Ioc (le_refl _) (Nat.floor_mono hy)) ?_
  intro n hn hn'
  have hl : ⌊M*v⌋₊ < n := lt_of_not_ge fun h => hn' (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,h⟩)
  rw [lowCount_eq hj hm hv, Nat.div_eq_of_lt hl]
  simp

theorem lowAt_ram (hM : M.Prime) (y v : ℝ) :
    (∑ n ∈ Ioc 0 ⌊y⌋₊, if M ∣ n then Λ n * (baseFloor M (v/n)/(M-1:ℝ)) else 0) =
      lowRam M (ramDepth M y) v := by
  by_cases hy : 1 ≤ y
  · rw [ramified_sum hM hy (fun n => baseFloor M (v/n)/(M-1:ℝ))]
    simp only [Nat.cast_pow,← sum_div,lowRam,ramDepth]
    ring
  · have h : ⌊y⌋₊ = 0 := Nat.eq_zero_of_not_pos (mt Nat.floor_pos.mp hy)
    simp [lowRam,ramDepth,h,Nat.log_zero_right]

theorem lowAt_sum (hM : M.Prime) (hj : 1 ≤ j) (hm : j < M) (hv : 0 ≤ v) (hy : M*v ≤ y) :
    ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n * lowAt M j v n = lower M j (ramDepth M y) v := by
  rw [lower,← lowAt_free hj hm hv hy,← lowAt_ram hM,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold lowAt
  split
  next hn => rw [lowCount_zero hj hn,mul_zero,zero_add]
  next => rw [add_zero]

theorem ordinaryLow_sum (hy : v ≤ y) :
    ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n * (⌊v/n⌋₊:ℝ) = ordinaryLow v := by
  symm
  refine sum_subset (Ioc_subset_Ioc (le_refl _) (Nat.floor_mono hy)) ?_
  intro n hn hn'
  have hl : ⌊v⌋₊ < n := lt_of_not_ge fun h => hn' (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,h⟩)
  rw [Nat.floor_div_natCast, Nat.div_eq_of_lt hl]
  simp

end
end Erdos137.Shift
#print axioms Erdos137.Shift.lowAt_sum
