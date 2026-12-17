import JSP300.ArchRootMetric
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Erdos364.ArchRoot
open Real Finset Matrix
open scoped ComplexConjugate
noncomputable section

def outer (u v : ℂ) : Herm2 := !![conj u*u,conj u*v;conj v*u,conj v*v]

theorem outer_energy (u v x y : ℂ) :
    energy (outer u v) x y = ‖u*x+v*y‖^2 := by
  have h : (conj x*(conj u*u*x+conj u*v*y)+conj y*(conj v*u*x+conj v*v*y)) =
      conj (u*x+v*y)*(u*x+v*y) := by
    rw [map_add,map_mul,map_mul]
    ring
  change (conj x*(conj u*u*x+conj u*v*y)+conj y*(conj v*u*x+conj v*v*y)).re = _
  rw [h,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem outer_trace (u v : ℂ) :
    (outer u v).trace = ↑(‖u‖^2+‖v‖^2 : ℝ) := by
  simp [Matrix.trace,Fin.sum_univ_two,outer,Complex.conj_mul']

theorem energy_add (A B : Herm2) (x y : ℂ) :
    energy (A+B) x y = energy A x y + energy B x y := by
  simp only [energy,Matrix.add_apply,← Complex.add_re]
  congr 1
  ring

theorem energy_scale (A : Herm2) (c : ℝ) (x y : ℂ) :
    energy ((c:ℂ) • A) x y = c*energy A x y := by
  unfold energy
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [← Complex.re_ofReal_mul]
  congr 1
  ring

variable {ι : Type*}

theorem energy_sum (S : Finset ι) (A : ι → Herm2) (x y : ℂ) :
    energy (∑ i ∈ S, A i) x y = ∑ i ∈ S, energy (A i) x y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [energy]
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,energy_add,ih]

def projector (t : ℂ) := ((↑(1+‖t‖^2 : ℝ):ℂ)⁻¹) • outer t 1

theorem proj_energy (t x y : ℂ) :
    energy (projector t) x y = (1+‖t‖^2)⁻¹ * ‖t*x+y‖^2 := by
  rw [projector,← Complex.ofReal_inv,energy_scale,outer_energy,one_mul]

theorem proj_trace (t : ℂ) : (projector t).trace = 1 := by
  rw [projector,trace_smul,outer_trace,smul_eq_mul,norm_one,one_pow,add_comm (‖t‖^2),
    inv_mul_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem scaled_outer (t a : ℂ) :
    outer (a*t) a = (↑(‖a‖^2*(1+‖t‖^2) : ℝ):ℂ) • projector t := by
  rw [projector,smul_smul,Complex.ofReal_mul,mul_assoc,mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr (by positivity)),mul_one,Complex.ofReal_pow,← Complex.conj_mul']
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [outer] <;> ring

variable [Fintype ι]

theorem frame_proj (t : ι → ℂ) :
    frame t = (↑((2:ℝ)/Fintype.card ι):ℂ) • ∑ i, projector (t i) := by
  ext i j : 1
  rw [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  unfold frame
  congr 1
  apply sum_congr rfl
  intro a _
  fin_cases i <;> fin_cases j <;> simp [projector,outer,div_eq_inv_mul]

end
end Erdos364.ArchRoot
