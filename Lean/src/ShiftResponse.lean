import ShiftTest
import ShiftMeas

namespace Erdos137.Shift.Slot
open Real Set MeasureTheory Filter Topology
noncomputable section

variable (s : Slot) (J : JumpTest) {a A B X K : ℝ}

def response (a A B X : ℝ) := ∫ u in a..X, J.eval u * s.density A B X u / u^2

lemma osc_int (hb : 0 < B) (ha : B < A) (hl : 0 < a) (hx : a ≤ X) :
    IntervalIntegrable (fun u => J.eval u * s.oscErr A B X u / u^2) volume a X :=
  J.int_weighted hl hx ((sawDelta_weak hb ha s.α).int X (hl.le.trans hx) a X hl hx)

lemma residue_int (hl : 0 < a) (hx : a ≤ X) :
    IntervalIntegrable (fun u => J.eval u * remainder (log X) u / u^2) volume a X :=
  J.int_weighted hl hx (rem_int a X (log X))

lemma noise_int (hb : 0 < B) (ha : B < A) (hl : 0 < a) (hx : a ≤ X)
    (hj : ∀ u, 0 < u → |J.eval u| ≤ K) :
    IntervalIntegrable (fun u => J.eval u * s.noise A B X u / u^2) volume a X := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  have hi := ((envelope_int 4 (s.premium+1) (s.bErr A B) hl hx).const_mul K).1
  have ho := (s.osc_int J hb ha hl hx).1.aestronglyMeasurable
  have hr := ((residue_int J hl hx).div_const 2).1.aestronglyMeasurable
  have hd : Measurable (fun u => J.eval u * s.density A B X u / u^2) :=
    (J.measurable.mul (s.density_meas A B X)).div (measurable_id.pow_const 2)
  apply hi.mono'
  · have he : (fun u => J.eval u * s.noise A B X u / u^2) =
        fun u => J.eval u * s.density A B X u / u^2 - J.eval u * s.oscErr A B X u / u^2 -
          J.eval u * remainder (log X) u / u^2 / 2 := by
      funext u
      unfold noise
      ring
    rw [he]
    exact (hd.aestronglyMeasurable.sub ho).sub hr
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr (s.noise_dom J hb ha hl hj X)

theorem response_eq (hb : 0 < B) (ha : B < A) (hl : 0 < a) (hx : a ≤ X)
    (hj : ∀ u, 0 < u → |J.eval u| ≤ K) :
    s.response J a A B X - test (J.weight a) (log X) / 2 =
      (∫ u in a..X, J.eval u * s.noise A B X u / u^2) +
        ∫ u in a..X, J.eval u * s.oscErr A B X u / u^2 := by
  have hn := s.noise_int J hb ha hl hx hj
  have ho := s.osc_int J hb ha hl hx
  have hr := (residue_int J hl hx).div_const 2
  rw [response,J.test_eq hl hx,sub_eq_iff_eq_add,← intervalIntegral.integral_div,
    ← intervalIntegral.integral_add hn ho,← intervalIntegral.integral_add (hn.add ho) hr]
  apply intervalIntegral.integral_congr
  intro u _
  unfold noise
  ring

theorem response_limit (hb : 0 < B) (ha : B < A) (hl : 0 < a)
    (hj : ∀ u, 0 < u → |J.eval u| ≤ K) :
    Tendsto (fun X => s.response J a A B X - test (J.weight a) (log X) / 2) atTop (𝓝 0) := by
  have h := (s.noise_limit J hb ha hl hj).add (J.sawDelta_limit hb ha s.α hl)
  rw [add_zero] at h
  exact h.congr' ((eventually_ge_atTop a).mono fun _ hx => (s.response_eq J hb ha hl hx hj).symm)

end
end Erdos137.Shift.Slot
#print axioms Erdos137.Shift.Slot.response_limit
