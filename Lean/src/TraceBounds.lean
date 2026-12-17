import TraceArithmetic

namespace Erdos137.Trace
open Real
noncomputable section

private theorem slope (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*(log b - log a) ≤ b - a := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rwa [log_div hb.ne' ha.ne',mul_sub a (b/a),mul_div_cancel₀ _ ha.ne',mul_one] at h

theorem discreteError (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ log (m.factorial:ℝ) + m - (m:ℝ)*log m ∧
    log (m.factorial:ℝ) + m - (m:ℝ)*log m ≤ 1 + log m := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 0 < (n:ℝ) := by exact_mod_cast hn
    have hf : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) hf]
    constructor
    · linarith only [ih.1,slope n (n+1) h (by positivity)]
    · linarith only [ih.2,slope (n+1) n (by positivity) h]

def remainder (u : ℝ) := log (⌊u⌋₊.factorial:ℝ) + u - u*log u

theorem remainderBound {u : ℝ} (hu : 1 ≤ u) :
    |remainder u| ≤ 1+log u := by
  let n := ⌊u⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hu)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : (n:ℝ) ≤ u := Nat.floor_le (by linarith)
  have hh : u < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have hlog := log_nonneg hu
  have hlg := log_le_log hp hl
  have hnn := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hd := discreteError n hn
  change |log (n.factorial:ℝ) + u - u*log u| ≤ 1+log u
  rw [abs_le]
  constructor
  · linarith only [hd.1,slope n u hp (by linarith),mul_le_mul_of_nonneg_right hh.le hlog]
  · linarith only [hd.2,slope u n (by linarith) hp,hlg,
      mul_le_mul_of_nonneg_right hl hnn]

def centered (u : ℝ) := log (⌊u⌋₊.factorial:ℝ) -
  9*log (⌊u/9⌋₊.factorial:ℝ) - log 9*u

theorem centeredBound {u : ℝ} (hu : 9 ≤ u) :
    |centered u| ≤ 10*(1+log u) := by
  have hp : 1 ≤ u/9 := by linarith
  have he : centered u = remainder u - 9*remainder (u/9) := by
    unfold centered remainder
    rw [log_div (by linarith) (by norm_num)]
    ring
  rw [he]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<9)]
  linarith only [remainderBound (show 1 ≤ u by linarith),remainderBound hp,
    log_le_log (show 0 < u/9 by linarith) (show u/9 ≤ u by linarith)]

theorem centeredZero {u : ℝ} (hu : u < 1) : centered u = -(log 9)*u := by
  have e (a : ℝ) (h : a < 1) : ⌊a⌋₊ = 0 := Nat.floor_eq_zero.mpr h
  simp [centered,e u hu,e (u/9) (by linarith)]

end
end Erdos137.Trace
#print axioms Erdos137.Trace.centeredBound
#print axioms Erdos137.Trace.centeredZero
