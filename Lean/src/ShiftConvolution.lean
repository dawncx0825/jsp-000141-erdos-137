import ShiftUpper

namespace Erdos137.Shift
open Real Finset
open scoped ArithmeticFunction
noncomputable section
variable {M j : ℕ} {A B X u : ℝ}

def centerRow (M j : ℕ) (A B u : ℝ) :=
  log M * ((carry (label M j) A B u:ℝ) - carryAvg M A B u)

def lowerRow (M j : ℕ) (A B u : ℝ) :=
  let N := ramDepth M (M*(A*u))
  lower M j N (A*u) - lower M j N (B*u) - ordinaryLow ((A-B)*u)

def ordinaryLower (A B u : ℝ) :=
  ordinaryLow (A*u) - ordinaryLow (B*u) - ordinaryLow ((A-B)*u)

lemma count_one (v : ℝ) : charge 1 v = ordinaryLow v := by
  simp [ordinaryLow_eq,charge,count]

theorem ordinary_convolution (A B X u : ℝ) :
    delta 1 A B u charge - ordinaryLower A B u - ordinaryUpper A B X u +
      mangoldtSum (X/u)/2 - sawDelta 1 A B X u = 0 := by
  simp only [delta,count_one,ordinaryLower,ordinaryUpper_eq]
  ring

theorem low_depth (hM : M.Prime) (v : ℝ) : v < (M:ℝ)^ramDepth M (M*v) := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM.pos
  have hh := ramDepth_lt hM (M*v)
  rw [pow_succ,mul_comm _ (M:ℝ)] at hh
  exact (mul_lt_mul_iff_right₀ hp).mp hh

theorem lowerRow_cancel (hM : M.Prime) (hj : 1 ≤ j) (hm : j < M) (hB : 0 < B)
    (hA : B < A) (hu : 0 < u) :
    delta (j/M) A B u charge + centerRow M j A B u - lowerRow M j A B u =
      -log M/(M-1:ℝ) * ((⌊M*(A*u)⌋:ℝ) - ⌊M*(B*u)⌋) := by
  have hp := hB.trans hA
  have hv := low_depth hM (A*u)
  have hw := (mul_lt_mul_of_pos_right hA hu).trans hv
  rw [delta,count_one,centerRow,carryAvg_eq hM,carry,Int.cast_sub,Int.cast_sub,
    ← rowCount_int hj hm.le (mul_pos hp hu).le,← rowCount_int hj hm.le (mul_pos hB hu).le]
  change rising (j/M) (rowCount M j (A*u)) - rising (j/M) (rowCount M j (B*u)) - _ + _ - _ = _
  unfold lowerRow
  dsimp only
  linear_combination (lower_cancel hj hm (mul_pos hp hu).le hv) -
    (lower_cancel hj hm (mul_pos hB hu).le hw)

theorem shifted_convolution_eq (hM : M.Prime) (hj : 1 ≤ j) (hm : j < M) (hB : 0 < B)
    (hA : B < A) (hu : 0 < u) (hx : u ≤ X) :
    delta (j/M) A B u charge + centerRow M j A B u - lowerRow M j A B u - upper M j A B X u +
      mangoldtSum (X/u)/2 - sawDelta (j/M) A B X u + M*(A-B)*u*log M/(M-1:ℝ) =
      log M/(M-1:ℝ) * (ramError M (X/u) (A*u) - ramError M (X/u) (B*u)) := by
  have hy : 1 ≤ X/u := (one_le_div hu).mpr hx
  rw [lowerRow_cancel hM hj hm hB hA hu,upper_eq hM hj hm,
    upperRam_eq hM hy,upperRam_eq hM hy]
  ring

theorem shifted_convolution (hM : M.Prime) (hj : 1 ≤ j) (hm : j < M) (hB : 0 < B)
    (hA : B < A) (hu : 0 < u) (hx : u ≤ X) :
    |delta (j/M) A B u charge + centerRow M j A B u - lowerRow M j A B u - upper M j A B X u +
      mangoldtSum (X/u)/2 - sawDelta (j/M) A B X u + M*(A-B)*u*log M/(M-1:ℝ)| ≤
      (M*log M/(M-1:ℝ))*(u/X) := by
  rw [shifted_convolution_eq hM hj hm hB hA hu hx]
  exact ramError_bound hM hu hx A B

end
end Erdos137.Shift
#print axioms Erdos137.Shift.ordinary_convolution
#print axioms Erdos137.Shift.shifted_convolution
