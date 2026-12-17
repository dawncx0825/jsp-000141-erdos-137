import ShiftUpperSlot

namespace Erdos137.Shift
open Real Finset
open scoped ArithmeticFunction
noncomputable section
variable {M j : ℕ} {A B X u y : ℝ}

def upperRam (M : ℕ) (y v : ℝ) :=
  ∑ n ∈ Ioc 0 ⌊y⌋₊, if M ∣ n then Λ n * (displaced M (n*v)/n) else 0

def ramError (M : ℕ) (y v : ℝ) :=
  Int.fract (M*((M:ℝ)^ramDepth M y * v))/(M:ℝ)^ramDepth M y

theorem upperRam_eq (hM : M.Prime) (hy : 1 ≤ y) (v : ℝ) :
    upperRam M y v = log M * (M*v - ramError M y v - ⌊M*v⌋) := by
  rw [upperRam,ramified_sum hM hy (fun n => displaced M (n*v)/n)]
  simp only [Nat.cast_pow,ramError]
  have he := highEnd v M (ramDepth M y) hM.pos
  unfold ramDepth at *
  congr 1
  linarith

theorem upper_eq (hM : M.Prime) (hj : 1 ≤ j) (hm : j < M) (A B X u : ℝ) :
    upper M j A B X u = mangoldtSum (X/u)/2 - sawDelta (j/M) A B X u +
      (upperRam M (X/u) (A*u) - upperRam M (X/u) (B*u))/(M-1:ℝ) := by
  rw [← rawUpper_eq]
  unfold upper rawUpper upperRam
  rw [← sum_sub_distrib,sum_div,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [upperSlot_eq hM hj hm, label, mul_left_comm A, mul_left_comm B]
  split <;> ring

theorem ramError_range (hM : M.Prime) (hu : 0 < u) (hx : u ≤ X) (v : ℝ) :
    ramError M (X/u) v ∈ Set.Icc 0 ((M:ℝ)*(u/X)) := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM.pos
  have hx' := hu.trans_le hx
  unfold ramError
  refine ⟨div_nonneg (Int.fract_nonneg _) (by positivity),?_⟩
  apply (div_le_div_of_nonneg_right (Int.fract_lt_one _).le (by positivity)).trans
  have ht := ramDepth_lt hM (X/u)
  rw [pow_succ,div_lt_iff₀ hu] at ht
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hx']
  linarith

theorem ramError_bound (hM : M.Prime) (hu : 0 < u) (hx : u ≤ X) (A B : ℝ) :
    |log M/(M-1:ℝ) * (ramError M (X/u) (A*u) - ramError M (X/u) (B*u))| ≤
      (M*log M/(M-1:ℝ))*(u/X) := by
  have hp : (1:ℝ) < M := by exact_mod_cast hM.one_lt
  have hq := div_nonneg (log_nonneg hp.le) (sub_nonneg.mpr hp.le)
  have hA := ramError_range hM hu hx (A*u)
  have hB := ramError_range hM hu hx (B*u)
  rw [abs_mul,abs_of_nonneg hq,show M*log M/(M-1:ℝ)*(u/X) = log M/(M-1:ℝ)*(M*(u/X)) by ring]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
    ⟨(sub_le_self _ hB.1).trans hA.2,(sub_le_self _ hA.1).trans hB.2⟩) hq

end
end Erdos137.Shift
#print axioms Erdos137.Shift.upper_eq
#print axioms Erdos137.Shift.upperRam_eq
#print axioms Erdos137.Shift.ramError_bound
