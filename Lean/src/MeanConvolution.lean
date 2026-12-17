import MeanHarmonic
import Mathlib.Algebra.Order.Floor.Semifield

namespace Erdos137.Shift
open Finset Real
open scoped ArithmeticFunction
noncomputable section

def mangoldtSum (y : ℝ) := ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n / n
def mertens (y : ℝ) := log y - mangoldtSum y - eulerMascheroniConstant

theorem conv {N : ℕ} (g : ℕ → ℝ) :
    ∑ n ∈ Ioc 0 N, log n * g n =
      ∑ d ∈ Ioc 0 N, Λ d * ∑ k ∈ Ioc 0 (N/d), g (d*k) := by
  have ht (n : ℕ) (hn : n ∈ Ioc 0 N) :
      log n * g n = ∑ d ∈ Ioc 0 N, if d ∣ n then Λ d * g n else 0 := by
    have he : (Ioc 0 N).filter (· ∣ n) = n.divisors := by
      ext d
      rw [mem_filter,mem_Ioc,Nat.mem_divisors]
      have h := mem_Ioc.mp hn
      exact ⟨fun a => ⟨a.2,h.1.ne'⟩,fun a =>
        ⟨⟨Nat.pos_of_dvd_of_pos a.1 h.1,(Nat.le_of_dvd h.1 a.1).trans h.2⟩,a.1⟩⟩
    rw [← sum_filter,he,← sum_mul,ArithmeticFunction.vonMangoldt_sum]
  rw [sum_congr rfl ht,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hp := (mem_Ioc.mp hd).1
  rw [← sum_filter,mul_sum]
  symm
  refine sum_bij (fun k _ => d*k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    have hh := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp hh.1,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hh.2⟩,dvd_mul_right ..⟩
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hp he
  · intro n hn
    obtain ⟨hn,⟨k,rfl⟩⟩ := mem_filter.mp hn
    have hh := mem_Ioc.mp hn
    refine ⟨k,mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (fun h => ?_),
      (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hh.2)⟩,rfl⟩
    simpa [h] using hh.1

theorem log_conv (N : ℕ) :
    ∑ n ∈ Ioc 0 N, log (n:ℝ) = ∑ d ∈ Ioc 0 N, Λ d * (↑(N/d):ℝ) := by
  simpa only [mul_one,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    using conv (N:=N) (fun _ => 1)

theorem harm_conv (y : ℝ) :
    logSum ⌊y⌋₊ = ∑ d ∈ Ioc 0 ⌊y⌋₊, Λ d / d * harm ⌊y/d⌋₊ := by
  have he := conv (N:=⌊y⌋₊) (fun k => (k:ℝ)⁻¹)
  unfold logSum
  conv_lhs => simp only [div_eq_mul_inv]
  rw [he]
  refine sum_congr rfl fun d _ => ?_
  rw [harm_sum,Nat.floor_div_natCast,mul_sum,mul_sum]
  exact sum_congr rfl fun k _ => by simp [Nat.cast_mul,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.harm_conv
