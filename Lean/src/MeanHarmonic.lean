import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Erdos137.Shift
open Finset Real
noncomputable section

local notation "γ" => Real.eulerMascheroniConstant

def harm (n : ℕ) : ℝ := (harmonic n : ℝ)
def logSum (N : ℕ) := ∑ i ∈ Ioc 0 N, log (i:ℝ) / i
def sqSum (N : ℕ) := ∑ i ∈ Ioc 0 N, (1:ℝ)/i^2

theorem harm_succ (n : ℕ) : harm (n+1) = harm n + 1 / ((n:ℝ)+1) := by
  simp [harm,harmonic_succ,one_div]

theorem harm_sum (n : ℕ) : harm n = ∑ i ∈ Ioc 0 n, (1:ℝ)/i := by
  induction n with
  | zero => simp [harm]
  | succ n ih => rw [sum_Ioc_succ_top (Nat.zero_le n),harm_succ,ih,Nat.cast_succ]

theorem gamma_bounds : 0 < γ ∧ γ < 1 :=
  ⟨lt_trans (by norm_num) one_half_lt_eulerMascheroniConstant,
   lt_trans eulerMascheroniConstant_lt_two_thirds (by norm_num)⟩

theorem harm_floor {y : ℝ} (hy : 1 ≤ y) :
    |harm ⌊y⌋₊ - γ - log y| ≤ 2/y := by
  let n := ⌊y⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hy)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl : (n:ℝ) ≤ y := Nat.floor_le (by linarith)
  have hu : y < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have h1 := eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have h2 := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  change harm n - log (n+1:ℝ) < γ at h1
  rw [eulerMascheroniSeq',if_neg (show n ≠ 0 by omega)] at h2
  change γ < harm n - log n at h2
  have hg := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [log_div (by positivity) hp.ne'] at hg
  have hs : log ((n:ℝ)+1) - log n ≤ 2/y := by
    apply hg.trans
    rw [show ((n:ℝ)+1)/n - 1 = 1/n by field_simp; ring]
    rw [div_le_div_iff₀ hp (by linarith : 0 < y)]
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ha := log_le_log hp hl
  have hb := log_le_log (by linarith : 0 < y) hu.le
  change |harm n - γ - log y| ≤ _
  rw [abs_le]
  constructor <;> linarith

theorem sq_bound (n : ℕ) : sqSum n ≤ 2 - 2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [sqSum]
  | succ n ih =>
    unfold sqSum at *
    rw [sum_Ioc_succ_top (Nat.zero_le n),Nat.cast_succ]
    apply (add_le_add_left ih _).trans
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem triangular (n : ℕ) :
    ∑ i ∈ Ioc 0 n, (harm i - γ)/i =
      ((harm n-γ)^2-γ^2+sqSum n)/2 := by
  induction n with
  | zero => simp [harm,sqSum]
  | succ n ih =>
    unfold sqSum at *
    rw [sum_Ioc_succ_top (Nat.zero_le n),ih,sum_Ioc_succ_top (Nat.zero_le n),
      Nat.cast_succ,harm_succ]
    simp only [one_div,← inv_pow]
    ring

theorem logSum_close (n : ℕ) :
    |logSum n - (harm n - γ)^2 / 2| ≤ 6 := by
  have hh : |(∑ i ∈ Ioc 0 n, (harm i - γ)/i) - logSum n| ≤ 2*sqSum n := by
    rw [logSum,← sum_sub_distrib,sqSum,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i hi => ?_
    have hp : (1:ℝ) ≤ i := by exact_mod_cast (mem_Ioc.mp hi).1
    have he := harm_floor hp
    rw [Nat.floor_natCast] at he
    rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ) < i by linarith)]
    exact (div_le_div_of_nonneg_right he (by positivity)).trans_eq (by ring)
  rw [triangular,abs_le] at hh
  have h0 : 0 ≤ sqSum n := sum_nonneg fun i _ => by positivity
  have h1 : sqSum n ≤ 2 := (sq_bound n).trans (sub_le_self _ (by positivity))
  have hg : γ^2 ≤ 1 := by nlinarith [gamma_bounds.1,gamma_bounds.2]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg γ]

theorem logSum_floor {y : ℝ} (hy : 1 ≤ y) :
    |logSum ⌊y⌋₊ - (log y)^2 / 2| ≤ 10 := by
  have h := harm_floor hy
  have hp : 0 < y := by linarith
  have hu : |harm ⌊y⌋₊ - γ + log y| ≤ 4*y := by
    rw [abs_le] at h ⊢
    have hd : 2/y ≤ 2 := div_le_self (by norm_num) hy
    constructor <;> linarith [log_nonneg hy,log_le_sub_one_of_pos hp]
  have hb := mul_le_mul h hu (abs_nonneg _) (by positivity)
  rw [← abs_mul,show 2/y*(4*y)=8 by field_simp; ring,abs_le] at hb
  have hc := abs_le.mp (logSum_close ⌊y⌋₊)
  rw [abs_le]
  constructor <;> nlinarith

end
end Erdos137.Shift
#print axioms Erdos137.Shift.logSum_floor
