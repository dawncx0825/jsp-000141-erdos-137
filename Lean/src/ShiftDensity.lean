import ShiftSlots
import ShiftEnvelope
import MeanSelect

namespace Erdos137.Shift
open Real Set MeasureTheory Filter Topology
noncomputable section

lemma fract_pos_ae {A : ℝ} (hA : 0 < A) (b : ℝ) :
    ∀ᵐ u : ℝ, 0 < Int.fract (A*u+b) := by
  have h : ∀ᵐ u : ℝ, ∀ k : ℤ, u ≠ (k-b)/A :=
    ae_all_iff.mpr fun k => volume.ae_ne _
  filter_upwards [h] with u hu
  apply lt_of_le_of_ne (Int.fract_nonneg _)
  intro he
  apply hu ⌊A*u+b⌋
  rw [eq_div_iff hA.ne']
  unfold Int.fract at he
  linarith

namespace Slot
variable (s : Slot) {A B X u : ℝ}

def density (A B X u : ℝ) :=
  carryRow s.α A B X u + s.stop A B X u + s.finite A B X u +
  rankMoment s.M A B X * u + logMoment s.M A B X

def oscErr (A B X u : ℝ) := sawDelta s.α A B X u - delta s.α A B u tilt

def bErr (A B X : ℝ) :=
  logMoment s.M A B X - (log (2*π) + offset s.M A B + log X)/2

def noise (A B X u : ℝ) := s.density A B X u - s.oscErr A B X u - remainder (log X) u/2

lemma bErr_lim (hb : 0 < B) (ha : B < A) :
    Tendsto (s.bErr A B) atTop (𝓝 0) := logMoment_lim s.pos_real hb ha

set_option maxHeartbeats 800000 in
theorem noise_bound (hb : 0 < B) (ha : B < A) (hu : 0 < u) (hx : u < X)
    (h1 : 0 < Int.fract (A*u+(1-s.α))) (h2 : 0 < Int.fract (B*u+(1-s.α)))
    (h3 : 0 < Int.fract ((A-B)*u)) :
    |s.noise A B X u| ≤ 4*major X u + (s.premium+1)*(u/X) + |s.bErr A B X| := by
  have hc := carry_row_bound s.mem hb ha hu hx h1 h2 h3
  have hf := s.finite_bound hb ha hu hx.le
  have hs := s.stop_bound A B hu hx
  have hr := mul_le_mul_of_nonneg_right (rank_error s.pos hb ha (hu.trans hx)) hu.le
  rw [← abs_of_pos hu,← abs_mul,abs_of_pos hu] at hr
  have he := le_abs_self (s.bErr A B X)
  have hd := neg_le_abs (s.bErr A B X)
  unfold bErr at he hd ⊢
  rw [s.offset_eq] at he hd ⊢
  rw [noise,density,oscErr,remainder,exp_log (hu.trans hx),clipped,
    ite_eq_left ((one_le_div hu).mpr hx.le),mertens,Real.log_div (hu.trans hx).ne' hu.ne']
  rw [Trace.gammaZero] at hc
  rw [show 1/X*u=u/X by ring] at hr
  rw [abs_le] at hc hf hs hr ⊢
  constructor <;> linarith only [hc.1,hc.2,hf.1,hf.2,hs.1,hs.2,hr.1,hr.2,he,hd]

theorem noise_ae (hb : 0 < B) (ha : B < A) (X : ℝ) :
    ∀ᵐ u : ℝ, 0 < u → u ≤ X →
      |s.noise A B X u| ≤ 4*major X u + (s.premium+1)*(u/X) + |s.bErr A B X| := by
  filter_upwards [fract_pos_ae (hb.trans ha) (1-s.α),fract_pos_ae hb (1-s.α),
    fract_pos_ae (sub_pos.mpr ha) 0, volume.ae_ne X] with u h1 h2 h3 hn hu hx
  exact s.noise_bound hb ha hu (lt_of_le_of_ne hx hn) h1 h2 (by simpa using h3)

end Slot
end
end Erdos137.Shift
#print axioms Erdos137.Shift.Slot.noise_ae
