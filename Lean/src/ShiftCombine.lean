import ShiftCount
import ShiftVanish

namespace Erdos137.Shift
open Real Set
noncomputable section

def delta (a A B u : ℝ) (f : ℝ → ℝ → ℝ) :=
  f a (A*u) - f a (B*u) - f 1 ((A-B)*u)

def coreLog (a A B : ℝ) :=
  if a = 1 then log B + log (A-B) - log A else log (A-B)

def slopeMass (A B : ℝ) := entropy A - entropy B - entropy (A-B)

def charge (a v : ℝ) := rising a (count a v)
def tilt (a v : ℝ) := pulse (v+(1-a))

def carryRow (a A B X u : ℝ) :=
  rowEnd a (A*u) (A*X) - rowEnd a (B*u) (B*X) - rowEnd 1 ((A-B)*u) ((A-B)*X)

lemma edge_delta {A B u : ℝ} (hB : 0 < B) (hA : B < A) (hu : 0 < u) (a : ℝ) :
    delta a A B u edge = -(coreLog a A B + log u)/2 := by
  have hp := hB.trans hA
  have hc := sub_pos.mpr hA
  simp only [delta,edge,coreLog,ite_true,Real.log_mul hp.ne' hu.ne',
    Real.log_mul hB.ne' hu.ne',Real.log_mul hc.ne' hu.ne']
  split <;> ring

theorem fixed_delta {A B u : ℝ} (hB : 0 < B) (hA : B < A) (hu : 0 < u) (a : ℝ) :
    delta a A B u fixedRow = delta a A B u charge - delta a A B u tilt -
      (Trace.gammaZero + coreLog a A B + log u)/2 := by
  have h := edge_delta hB hA hu a
  unfold delta at *
  unfold charge tilt fixedRow
  linear_combination h

theorem carry_row_bound {a A B X u : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hA : B < A)
    (hu : 0 < u) (hx : u < X) (hdA : 0 < Int.fract (A*u+(1-a)))
    (hdB : 0 < Int.fract (B*u+(1-a))) (hdC : 0 < Int.fract ((A-B)*u)) :
    |carryRow a A B X u + slopeMass A B*u - delta a A B u charge + delta a A B u tilt +
      (Trace.gammaZero + coreLog a A B + log u)/2| ≤ 3*major X u := by
  have h1 := row_bound ha (hB.trans hA) hu hx hdA
  have h2 := row_bound ha hB hu hx hdB
  have h3 := row_bound (a:=1) ⟨one_pos,le_rfl⟩ (sub_pos.mpr hA) hu hx
    (by simpa using hdC)
  have hf := fixed_delta hB hA hu a
  unfold delta at hf
  unfold carryRow slopeMass entropy delta
  rw [abs_le] at *
  constructor <;> linarith only [hf,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

end
end Erdos137.Shift
#print axioms Erdos137.Shift.carry_row_bound
