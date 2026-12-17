import ShiftSine

namespace Erdos137.Shift
open Real Finset
noncomputable section

def rising (a : ℝ) (m : ℕ) := ∑ k ∈ range m, log (k+a)

theorem rising_eq {a : ℝ} (ha : 0 < a) (m : ℕ) :
    rising a m = logGamma (m+a) - logGamma a := by
  induction m with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising,sum_range_succ,← rising,ih,Nat.cast_succ,
      show (n:ℝ)+1+a = n+a+1 by ring,logGamma_shift (show 0 < (n:ℝ)+a by positivity)]
    ring

def direct (a v : ℝ) (k : ℕ) :=
  if k+a < v then log (k+a) - log (v-(k+a)) - 2 * Trace.gammaZero
  else log (k+a-v) - log (k+a)

def reflected (b v : ℝ) (k : ℕ) := log (k+b) - log (k+b+v)

lemma direct_init {a v d : ℝ} {m : ℕ}
    (hd : 0 < d) (hv : v = m+a-1+d) :
    (∑ k ∈ range m, direct a v k) = rising a m - rising d m - m * (2*Trace.gammaZero) := by
  have h (k : ℕ) (hk : k ∈ range m) : direct a v k =
      log (k+a) - log (↑(m-1-k:ℕ)+d) - 2*Trace.gammaZero := by
    have h1 : k+1 ≤ m := mem_range.mp hk
    have h2 : (k:ℝ)+1 ≤ m := by exact_mod_cast h1
    rw [direct,ite_eq_left (by linarith), Nat.cast_sub (by omega : k ≤ m-1),
      Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,
      show v-(↑k+a) = m-1-k+d by linarith]
  rw [sum_congr rfl h,sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_range_reflect (fun k => log (k+d)) m]
  rfl

lemma direct_final {a v d : ℝ} {m : ℕ}
    (hd : d < 1) (hv : v = m+a-1+d) (n : ℕ) :
    (∑ k ∈ range n, direct a v (m+k)) = rising (1-d) n - rising (m+a) n := by
  rw [rising,rising,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hk := Nat.cast_nonneg (α:=ℝ) k
  rw [direct,Nat.cast_add, ite_eq_right (by linarith),show (m:ℝ)+k+a-v=k+(1-d) by linarith,
    show (m:ℝ)+k+a=k+(m+a) by ring]

lemma reflected_sum {b v : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (L : ℕ) :
    (∑ k ∈ range L, reflected b v k) =
      logGamma (L+b) - logGamma b - (logGamma (L+b+v) - logGamma (b+v)) := by
  unfold reflected
  simp_rw [add_assoc (↑_ : ℝ) b v]
  rw [sum_sub_distrib,← rising,← rising,rising_eq hb,rising_eq (add_pos_of_pos_of_nonneg hb hv)]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.direct_init
#print axioms Erdos137.Shift.direct_final
