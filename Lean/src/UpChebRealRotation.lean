import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace Erdos137.PrimeSplit
open Real
open scoped Classical
noncomputable section

def Hits (R ε x : ℝ) : Prop := ∃ j : ℤ, |x - j*R| ≤ ε

private theorem round_positive {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ∃ (i : ℕ) (j : ℤ), i*d ≤ 1 ∧ |i*d-x-j| ≤ d := by
  let a := Int.fract x
  let i := ⌊a/d⌋₊
  have hi : (i:ℝ)*d ≤ a := (le_div_iff₀ hd).mp (Nat.floor_le
    (div_nonneg (Int.fract_nonneg _) hd.le))
  have ha : a < ((i:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (a/d))
  refine ⟨i,-⌊x⌋,hi.trans (Int.fract_lt_one x).le,?_⟩
  rw [Int.cast_neg,abs_le]
  unfold a Int.fract at hi ha
  constructor <;> linarith

private theorem round_signed {d : ℝ} (hd : 0 < |d|) (x : ℝ) :
    ∃ (i : ℕ) (j : ℤ), i*|d| ≤ 1 ∧ |i*d-x-j| ≤ |d| := by
  rcases ne_iff_lt_or_gt.mp (abs_pos.mp hd) with h|h
  · obtain ⟨i,j,hi,hj⟩ := round_positive (neg_pos.mpr h) (-x)
    rw [abs_of_neg h]
    refine ⟨i,-j,hi,?_⟩
    rw [Int.cast_neg,← abs_neg (i*d-x- -j)]
    convert hj using 2
    ring
  · rw [abs_of_pos h]
    exact round_positive h x

theorem rotation {R h δ : ℝ} (hR : 0 < R) (hd : 0 < δ)
    (n : ℕ) (hn : 1 ≤ n)
    (avoid : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ m : ℤ, δ ≤ |k*h/R-m|)
    (x : ℝ) :
    ∃ a : ℕ, (a:ℝ) ≤ n/δ ∧ Hits R (R/(n+1)) (a*h-x) := by
  obtain ⟨k,hk,hkn,hk'⟩ := exists_nat_abs_mul_sub_round_le (h/R) hn
  rw [← mul_div_assoc] at hk'
  let m := round (k*h/R)
  let d := k*h/R-m
  have hdl : δ ≤ |d| := avoid k hk hkn m
  have hdu : |d| ≤ 1/(n+1) := hk'
  obtain ⟨i,j,hi,hj⟩ := round_signed (hd.trans_le hdl) (x/R)
  refine ⟨i*k,?_,i*m+j,?_⟩
  · rw [Nat.cast_mul,le_div_iff₀ hd,mul_right_comm]
    have hle : i*δ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hdl (Nat.cast_nonneg _)).trans hi
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hle).trans (by exact_mod_cast hkn)
  · have he := mul_le_mul_of_nonneg_right (hj.trans hdu) hR.le
    have he' : |(i*d - x/R - j)*R| ≤ R/(n+1) := by
      rw [abs_mul,abs_of_pos hR]
      exact he.trans_eq (by ring)
    push_cast
    convert he' using 2
    unfold d
    field_simp
    ring

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.rotation
