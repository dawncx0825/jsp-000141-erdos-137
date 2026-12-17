import ShiftFTC
import ShiftSlots

namespace Erdos137.Shift
open Real Finset Set
noncomputable section

def streak (a A X : ℝ) (f : ℝ → ℝ) :=
  ∑ k ∈ range (count a (A*X)), f ((k+a)/A)

def jumps (a A B X : ℝ) (f : ℝ → ℝ) :=
  streak a A X f - streak a B X f - streak 1 (A-B) X f -
    carry (1-a) A B X * f X

lemma direct_eq {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (k : ℕ) (u : ℝ) (hn : (k:ℝ)+a ≠ A*u) :
    direct a (A*u) k / 2 = near ((k+a)/A) u := by
  have hp := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) ha
  have he : ((k:ℝ)+a)/A < u ↔ (k:ℝ)+a < A*u := by rw [div_lt_iff₀ hA,mul_comm u]
  simp only [direct,near,he,Real.log_div hp.ne' hA.ne']
  split
  next h =>
    rw [show u-((k:ℝ)+a)/A = (A*u-(k+a))/A by field_simp,
      Real.log_div (sub_pos.mpr h).ne' hA.ne']
    ring
  next _ =>
    rw [show ((k:ℝ)+a)/A-u = (k+a-A*u)/A by field_simp,
      Real.log_div (sub_ne_zero.mpr hn) hA.ne']
    ring

lemma reflected_eq {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    reflected a (A*u) k / 2 = far ((k+a)/A) u := by
  have hp := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) ha
  rw [reflected,far,Real.log_div hp.ne' hA.ne',
    show ((k:ℝ)+a)/A+u = (k+a+A*u)/A by field_simp,
    Real.log_div (by positivity) hA.ne']
  ring

lemma row_jumps {a A u : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hA : 0 < A) (hu : 0 < u)
    (h : 0 < Int.fract (A*u+(1-a))) (X : ℝ) :
    rowEnd a (A*u) (A*X) = streak a A X (fun p => near p u) +
      streak (opp a) A X (fun p => far p u) := by
  rw [rowEnd,archRow,add_div,sum_div,sum_div,streak,streak]
  congr 1
  · refine sum_congr rfl fun k _ => direct_eq ha.1 hA k u ?_
    intro he
    rw [show A*u+(1-a) = ((k+1:ℕ):ℝ) by push_cast; linarith,Int.fract_natCast] at h
    exact lt_irrefl _ h
  exact sum_congr rfl fun k _ => reflected_eq (opp_mem ha).1 hA k hu

theorem Slot.split_row (s : Slot) {A B X u : ℝ} (hb : 0 < B) (ha : B < A) (hu : 0 < u)
    (hx : u < X) (h1 : 0 < Int.fract (A*u+(1-s.α))) (h2 : 0 < Int.fract (B*u+(1-s.α)))
    (h3 : 0 < Int.fract ((A-B)*u)) :
    carryRow s.α A B X u + s.stop A B X u =
      jumps s.α A B X (fun p => near p u) + jumps (opp s.α) A B X (fun p => far p u) := by
  rw [carryRow,row_jumps s.mem (hb.trans ha) hu h1,row_jumps s.mem hb hu h2,
    row_jumps (a:=1) ⟨one_pos,le_rfl⟩ (sub_pos.mpr ha) hu (by simpa using h3),jumps,jumps,
    show opp 1 = 1 by simp [opp],Slot.stop]
  rw [show near X u = (log (X-u)-log X)/2 by rw [near,ite_eq_right hx.not_gt],
    show far X u = (log X-log (X+u))/2 by rfl]
  ring

end
end Erdos137.Shift
#print axioms Erdos137.Shift.Slot.split_row
