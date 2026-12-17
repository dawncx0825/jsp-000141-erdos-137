import ShiftProduct
import ShiftTail

namespace Erdos137.Shift
open Real Finset
noncomputable section

def Q (d : ℝ) := (logGamma d - logGamma (1-d))/2

def archRow (a b v : ℝ) (N L : ℕ) :=
  ((∑ k ∈ range N, direct a v k) + ∑ k ∈ range L, reflected b v k)/2

lemma direct_sum {a v d : ℝ} (ha : 0 < a) {m N : ℕ} (hm : m ≤ N)
    (hd : 0 < d) (hd' : d < 1) (hv : v = m+a-1+d) :
    (∑ k ∈ range N, direct a v k) =
      2*rising a m - logGamma (N+a) + logGamma a - logGamma (m+d) +
      2*Q d + logGamma (N+a-v) - m * (2*Trace.gammaZero) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [sum_range_add,direct_init hd hv,direct_final hd' hv,
    rising_eq ha,rising_eq hd,rising_eq (sub_pos.mpr hd'),
    rising_eq (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ha),Q,Nat.cast_add,
    show (m:ℝ)+n+a-v=n+(1-d) by linarith,show (m:ℝ)+n+a=n+(m+a) by ring]
  ring

theorem arch_identity {a b v d : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ v)
    {m N : ℕ} (hm : m ≤ N) (hd : 0 < d) (hd' : d < 1) (he : v = m+a-1+d) (L : ℕ) :
    archRow a b v N L = rising a m - m*Trace.gammaZero + Q d +
      (logGamma a - logGamma b + logGamma (b+v) - logGamma (m+d))/2 +
      tail (N+a) (L+b) v := by
  rw [archRow,direct_sum ha hm hd hd' he,reflected_sum hb hv,tail]
  ring

theorem arch_shifted {a v d : ℝ} (ha : 0 < a) (ha' : a < 1) (hv : 0 ≤ v)
    {m N : ℕ} (hm : m ≤ N) (hd : 0 < d) (hd' : d < 1) (he : v = m+a-1+d) (L : ℕ) :
    archRow a (1-a) v N L = rising a m - m*Trace.gammaZero + Q d +
      Q a + tail (N+a) (L+(1-a)) v := by
  rw [arch_identity ha (sub_pos.mpr ha') hv hm hd hd' he,show 1-a+v=m+d by linarith]
  simp only [Q]
  ring

theorem arch_plain {v d : ℝ} (hv : 0 < v) {m N : ℕ} (hm : m ≤ N)
    (hd : 0 < d) (hd' : d < 1) (he : v = m+d) :
    archRow 1 1 v N N = rising 1 m - m*Trace.gammaZero + Q d +
      log v / 2 + tail (N+1) (N+1) v := by
  rw [arch_identity one_pos one_pos hv.le hm hd hd' (by linarith : v=m+1-1+d),
    ← he,add_comm 1 v,logGamma_shift hv]
  ring

end
end Erdos137.Shift
#print axioms Erdos137.Shift.arch_shifted
#print axioms Erdos137.Shift.arch_plain
