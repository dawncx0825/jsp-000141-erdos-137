import ShiftConvex

namespace Erdos137.Shift
open Real Set
noncomputable section

def tail (c r v : ℝ) :=
  (logGamma (c-v) - logGamma c + logGamma r - logGamma (r+v))/2

def major (X u : ℝ) := (log (X+u) - log (X-u))/2

theorem tail_bound {c r T v : ℝ} (hc : c ∈ Icc T (T+1)) (hr : r ∈ Icc T (T+1))
    (hv : 0 ≤ v) (hT : v < T) :
    |tail c r v + (H (T+v) - H (T-v))/2| ≤ major T v := by
  have h1 := gamma_bound (sub_pos.mpr hT) (sub_le_self T hv)
    (sub_nonneg.mpr hc.1) (by linarith [hc.2] : c - T ≤ 1)
  have h2 := gamma_bound (hv.trans_lt hT) (le_add_of_nonneg_right hv)
    (sub_nonneg.mpr hr.1) (by linarith [hr.2] : r - T ≤ 1)
  rw [show T+(c-T) = c by ring, show T-v+(c-T) = c-v by ring, abs_le] at h1
  rw [show T+(r-T) = r by ring, show T+v+(r-T) = r+v by ring, abs_le] at h2
  rw [tail,major,abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

lemma H_scale {A t : ℝ} (ha : 0 < A) (ht : 0 < t) :
    H (A*t) = A*H t + A*t*log A := by
  rw [H,H,Real.log_mul ha.ne' ht.ne']
  ring

def Hdiff (X u : ℝ) := (H (X+u) - H (X-u))/2

theorem tail_scaled {c r A X u : ℝ} (hA : 0 < A)
    (hc : c ∈ Icc (A*X) (A*X+1)) (hr : r ∈ Icc (A*X) (A*X+1))
    (hu : 0 ≤ u) (hX : u < X) :
    |tail c r (A*u) + A * Hdiff X u + A * log A * u| ≤ major X u := by
  have hp := sub_pos.mpr hX
  have hq := add_pos_of_pos_of_nonneg (hu.trans_lt hX) hu
  have h := tail_bound hc hr (mul_nonneg hA.le hu) (mul_lt_mul_of_pos_left hX hA)
  rw [major,← mul_add,← mul_sub,H_scale hA hq,H_scale hA hp,
    Real.log_mul hA.ne' hq.ne',Real.log_mul hA.ne' hp.ne'] at h
  simpa only [show log A + log (X+u) - (log A + log (X-u)) = log (X+u)-log (X-u) by ring,
    show tail c r (A*u) + (A*H (X+u) + A*(X+u)*log A - (A*H (X-u) + A*(X-u)*log A))/2 =
      tail c r (A*u) + A * Hdiff X u + A * log A * u by unfold Hdiff; ring, major] using h

end
end Erdos137.Shift
#print axioms Erdos137.Shift.tail_scaled
