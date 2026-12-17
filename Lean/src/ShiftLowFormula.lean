import ShiftLowCount
import ShiftCorrection
import ShiftProduct

namespace Erdos137.Shift
open Real Finset
open scoped ArithmeticFunction
noncomputable section

variable {M j N : ℕ} {v : ℝ}

theorem lowFree_eq (hj : 1 ≤ j) (hm : j < M) (hv : 0 ≤ v) :
    lowFree M j v = rowCount M j v * log M + rising (j/M) (rowCount M j v) := by
  let g (q : ℕ) : ℝ := if q%M = j then 1 else 0
  have he := conv (N:=⌊M*v⌋₊) g
  have hf (q : ℕ) : log (q:ℝ) * g q = if q%M = j then log q else 0 := by
    unfold g; split <;> simp
  simp_rw [hf] at he
  rw [residue_sum hj hm hv (fun q => log q)] at he
  unfold lowFree
  simp_rw [lowCount_eq hj hm hv]
  change (∑ n ∈ Ioc 0 ⌊M*v⌋₊, Λ n * ∑ q ∈ Ioc 0 (⌊M*v⌋₊/n), g (n*q)) = _
  rw [← he,rising]
  have hc : (rowCount M j v:ℝ)*log M = ∑ _k ∈ range (rowCount M j v), log M := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [hc,← sum_add_distrib]
  have hp : (0:ℝ) < M := by exact_mod_cast hj.trans hm.le
  have ht : (0:ℝ) < j := by exact_mod_cast hj
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [← log_mul hp.ne' (by positivity : (k:ℝ)+j/M ≠ 0)]
  congr 1
  field_simp

def ordinaryLow (v : ℝ) := ∑ n ∈ Ioc 0 ⌊v⌋₊, Λ n * (⌊v/n⌋₊:ℝ)

theorem ordinaryLow_eq (v : ℝ) : ordinaryLow v = rising 1 ⌊v⌋₊ := by
  unfold ordinaryLow
  simp_rw [Nat.floor_div_natCast]
  rw [← log_conv]
  generalize ⌊v⌋₊ = n
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    unfold rising at *
    rw [sum_Ioc_succ_top (Nat.zero_le _),ih,sum_range_succ,Nat.cast_succ]

def lowRam (M N : ℕ) (v : ℝ) :=
  log M / (M-1:ℝ) * ∑ k ∈ range N, baseFloor M (v/(M:ℝ)^(k+1))

def lower (M j N : ℕ) (v : ℝ) := lowFree M j v + lowRam M N v

theorem lowRam_eq (hM : 1 ≤ M) (hv : 0 ≤ v) (hN : v < (M:ℝ)^N) :
    lowRam M N v = log M/(M-1:ℝ) * ⌊v⌋ := by
  have he := lowEnd hv hM hN
  rw [baseFloor] at he
  unfold lowRam
  congr 1
  linarith

theorem lower_eq (hj : 1 ≤ j) (hm : j < M) (hv : 0 ≤ v) (hN : v < (M:ℝ)^N) :
    lower M j N v = rowCount M j v * log M + rising (j/M) (rowCount M j v) +
      log M/(M-1:ℝ) * ⌊v⌋ := by
  rw [lower,lowFree_eq hj hm hv,lowRam_eq (hj.trans hm.le) hv hN]

/-- The remaining correction after the archimedean rising product and
the same-frequency centered charge have both been included. -/
theorem lower_cancel (hj : 1 ≤ j) (hm : j < M) (hv : 0 ≤ v) (hN : v < (M:ℝ)^N) :
    rising (j/M) (rowCount M j v) +
      log M * ((rowCount M j v:ℝ) - baseFloor M v/(M-1:ℝ)) - lower M j N v =
        -log M/(M-1:ℝ) * ⌊M*v⌋ := by
  rw [lower_eq hj hm hv hN,baseFloor]
  ring

end
end Erdos137.Shift
#print axioms Erdos137.Shift.ordinaryLow_eq
#print axioms Erdos137.Shift.lower_cancel
