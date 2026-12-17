import ShiftLow
import Mathlib.Data.Nat.Log

namespace Erdos137.Shift
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section
variable {M : ℕ} {y : ℝ}

/-- Exact restriction of a Mangoldt sum to the ramified prime. -/
theorem ramified_sum (hM : M.Prime) (hy : 1 ≤ y) (g : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 ⌊y⌋₊, (if M ∣ n then Λ n * g n else 0)) =
    Real.log M * ∑ k ∈ range (Nat.log M ⌊y⌋₊), g (M^(k+1)) := by
  have hy' : ⌊y⌋₊ ≠ 0 := (Nat.floor_pos.mpr hy).ne'
  rw [mul_sum,← sum_filter]
  let S := (Ioc 0 ⌊y⌋₊).filter (fun n => M ∣ n)
  have hf : ∑ n ∈ S, Λ n * g n = ∑ n ∈ S.filter (fun n => Λ n ≠ 0), Λ n * g n := by
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : Λ n = 0 <;> simp [h]
  rw [hf]
  symm
  refine sum_bij (fun k _ => M^(k+1)) ?_ ?_ ?_ ?_
  · intro k hk
    have hl : M^(k+1) ≤ ⌊y⌋₊ := (Nat.le_log_iff_pow_le hM.one_lt hy').mp (mem_range.mp hk)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨pow_pos hM.pos _,hl⟩,
      dvd_pow_self _ (Nat.succ_ne_zero k)⟩,vonMangoldt_ne_zero_iff.mpr
      ((isPrimePow_nat_iff _).mpr ⟨M,k+1,hM,by omega,rfl⟩)⟩
  · intro k _ l _ he
    exact Nat.succ.inj ((pow_right_strictMono₀ hM.one_lt).injective he)
  · intro n hn
    obtain ⟨hn1,hn2⟩ := mem_filter.mp hn
    obtain ⟨hl,hd⟩ := mem_filter.mp hn1
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hn2)
    have he := (Nat.prime_dvd_prime_iff_eq hM hp).mp (hM.dvd_of_dvd_pow hd)
    subst p
    have hk' := (Nat.le_log_iff_pow_le hM.one_lt hy').mpr (mem_Ioc.mp hl).2
    exact ⟨k-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hk]⟩
  · intro k _
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero k),vonMangoldt_apply_prime hM]

def ramDepth (M : ℕ) (y : ℝ) := Nat.log M ⌊y⌋₊

theorem ramDepth_lt (hM : M.Prime) (y : ℝ) :
    y < (M:ℝ)^(ramDepth M y + 1) := by
  have h := Nat.lt_pow_succ_log_self hM.one_lt ⌊y⌋₊
  have he : (⌊y⌋₊:ℝ) + 1 ≤ (M:ℝ)^(ramDepth M y + 1) := by
    unfold ramDepth
    exact_mod_cast h
  exact (Nat.lt_floor_add_one y).trans_le he

end
end Erdos137.Shift
#print axioms Erdos137.Shift.ramified_sum
