import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- A trace majorant for precisely the two bands [3/25,3/10] and [3/10,1]
in reciprocal frequency. The prime sum after applying the von Mangoldt
operator collapses to two factorials with no prime number theorem. -/
namespace Erdos137.Trace
open Finset Real
noncomputable section

theorem sumLogFact (N m : ℕ) (hm : m ≤ N) :
    (∑ i ∈ range (N+1), ArithmeticFunction.vonMangoldt i * ((m/i:ℕ):ℝ)) =
      log (m.factorial:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hd : (range (N+1)).filter (fun i => i ∣ m+1) = (m+1).divisors := by
      ext i
      simp only [mem_filter,mem_range,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h => ⟨by have := Nat.le_of_dvd (by omega : 0 < m+1) h.1; omega,h.1⟩⟩
    have he (i : ℕ) :
        ArithmeticFunction.vonMangoldt i * (((m+1)/i:ℕ):ℝ) =
        ArithmeticFunction.vonMangoldt i * ((m/i:ℕ):ℝ) +
          (if i ∣ m+1 then ArithmeticFunction.vonMangoldt i else 0) := by
      rw [Nat.succ_div]
      split_ifs <;> simp [mul_add]
    simp_rw [he]
    rw [sum_add_distrib,← sum_filter,hd,ArithmeticFunction.vonMangoldt_sum,
      ih (by omega),Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity)
        (by exact_mod_cast (Nat.factorial_pos m).ne'),add_comm]

def carry (u : ℝ) : ℕ := ⌊u⌋₊ % 9

theorem carryBound (u : ℝ) : carry u ≤ 8 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem carryBand {u : ℝ} (h : 1 ≤ u) (hu : u ≤ 25/3) : 1 ≤ carry u := by
  have h1 : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using h)
  have h9 : ⌊u⌋₊ < 9 := (Nat.floor_lt (by linarith : 0 ≤ u)).mpr (by norm_num; linarith)
  rwa [carry,Nat.mod_eq_of_lt h9]

theorem carry_eq (u : ℝ) :
    (carry u : ℝ) = (⌊u⌋₊:ℝ) - 9*(⌊u/9⌋₊:ℝ) := by
  have he : ⌊u/9⌋₊ = ⌊u⌋₊/9 := by simpa using Nat.floor_div_natCast u 9
  rw [he,eq_sub_iff_add_eq,carry]
  exact_mod_cast Nat.mod_add_div ⌊u⌋₊ 9

/-- The sum can be taken up to any integer above the frequency. -/
theorem primeConvolution (N : ℕ) (u : ℝ) (h : ⌊u⌋₊ ≤ N) :
    (∑ i ∈ range (N+1), ArithmeticFunction.vonMangoldt i * (carry (u/i):ℝ)) =
      log (⌊u⌋₊.factorial:ℝ) - 9*log (⌊u/9⌋₊.factorial:ℝ) := by
  have h9 : ⌊u/9⌋₊ ≤ N := by
    have e : ⌊u/9⌋₊ = ⌊u⌋₊/9 := by simpa using Nat.floor_div_natCast u 9
    rw [e]
    exact (Nat.div_le_self _ _).trans h
  rw [← sumLogFact N _ h,← sumLogFact N _ h9,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [carry_eq,div_right_comm u (i:ℝ) 9,Nat.floor_div_natCast,Nat.floor_div_natCast]
  ring

end
end Erdos137.Trace
#print axioms Erdos137.Trace.carryBand
#print axioms Erdos137.Trace.primeConvolution
