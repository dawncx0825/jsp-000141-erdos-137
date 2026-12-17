import GeomTariffTest

namespace Erdos137.Up
open OAI.NumberTheory.Beal WindowPrice Real Filter
open scoped Topology
noncomputable section

/-- A pair of extra ordinary windows keeps the joint batch disjoint even
when neighbouring active pieces have a common endpoint. -/
structure Padding where
  z : ℝ
  pos : 0 < z
  small : z < 1

namespace Padding
variable (d : Padding) (B : Band)

def left : Band := ⟨d.z*B.lo,B.lo,mul_pos d.pos B.pos,mul_lt_of_lt_one_left B.pos d.small⟩
def right : Band := ⟨B.hi,B.hi/d.z,B.hi_pos,(lt_div_iff₀ d.pos).mpr
  (mul_lt_of_lt_one_right B.hi_pos d.small)⟩

theorem coverage (x : ℝ) : (x ∈ d.left B ∨ x ∈ B ∨ x ∈ d.right B) ↔
    d.z*B.lo ≤ x ∧ x < B.hi/d.z := by
  have hl := (d.left B).lt
  have hh := (d.right B).lt
  simp only [Band.mem_iff,left,right] at *
  grind [Band.lt]

theorem ratios :
    (d.left B).lo / (d.left B).hi = d.z ∧ (d.right B).lo / (d.right B).hi = d.z := by
  simp only [left,right,mul_div_cancel_right₀ _ B.pos.ne',div_div_eq_mul_div]
  field_simp [B.hi_pos.ne']
  trivial

theorem widths :
    (d.left B).width + (d.right B).width = (1-d.z)*(1/(d.z*B.lo)+1/B.hi) := by
  simp only [Band.width,left,right]
  field_simp [d.pos.ne',B.pos.ne',B.hi_pos.ne']

theorem lengths :
    (d.left B).len = -log d.z ∧ (d.right B).len = -log d.z := by
  simp only [Band.len_eq,left,right,log_mul d.pos.ne' B.pos.ne',
    log_div B.hi_pos.ne' d.pos.ne']
  constructor <;> ring

def edgeRate (R : ℝ) := (1-d.z)*(psi d.z+R)

theorem edgeRate_eq (R : ℝ) : d.edgeRate R =
    ((1-d.z)*(1-eulerMascheroniConstant) - (1-d.z)*log (1-d.z) - d.z*log d.z)/2 +
    (1-d.z)*R := by
  unfold edgeRate psi
  have h := (sub_pos.mpr d.small).ne'
  field_simp

end Padding
end
end Erdos137.Up
#print axioms Erdos137.Up.Padding.coverage
#print axioms Erdos137.Up.Padding.widths
#print axioms Erdos137.Up.Padding.edgeRate_eq
