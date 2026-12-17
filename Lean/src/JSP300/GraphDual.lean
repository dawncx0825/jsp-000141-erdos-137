import JSP300.ArchRootMetric
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic

namespace Erdos364.ArchRoot
open Matrix Real
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {A : Herm2}

theorem det_upper (hA : A.PosDef) :
    ‖A.det‖ ≤ (A.trace.re/2)^2 := by
  have hd : A.det.re = ‖A.det‖ := by
    exact congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hA.det_pos.le)
  have h0 : A 0 0 = ↑‖A 0 0‖ := Complex.eq_coe_norm_of_nonneg hA.diag_pos.le
  have h1 : A 1 1 = ↑‖A 1 1‖ := Complex.eq_coe_norm_of_nonneg hA.diag_pos.le
  have h2 : A 0 1 = conj (A 1 0) := (hA.isHermitian.apply 0 1).symm
  rw [← hd,Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two]
  simp only [diag_apply,h2,Complex.conj_mul',← Complex.ofReal_pow,Complex.sub_re,Complex.ofReal_re]
  conv_lhs => lhs; rw [h0,h1,← Complex.ofReal_mul,Complex.ofReal_re]
  conv_rhs => rw [h0,h1,← Complex.ofReal_add,Complex.ofReal_re]
  nlinarith only [sq_nonneg (‖A 0 0‖-‖A 1 1‖),sq_nonneg ‖A 1 0‖]

abbrev Vec2 := Fin 2 → ℂ

def sqLen (v : Vec2) : ℝ := ‖v 0‖^2+‖v 1‖^2

theorem cauchy2 (u v : Vec2) :
    ‖star u ⬝ᵥ v‖^2 ≤ sqLen u * sqLen v := by
  rw [dotProduct,Fin.sum_univ_two]
  have hh := norm_add_le (star u 0 * v 0) (star u 1 * v 1)
  simp only [norm_mul,Pi.star_apply,norm_star] at hh
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  unfold sqLen
  nlinarith only [sq_nonneg (‖u 0‖*‖v 1‖-‖u 1‖*‖v 0‖)]

theorem vec_energy (A : Herm2) (v : Vec2) :
    (star v ⬝ᵥ A *ᵥ v).re = energy A (v 0) (v 1) := by
  simp [dotProduct,mulVec,Fin.sum_univ_two,energy]

theorem dual_upper (hA : A.PosDef) {b : ℝ} (hb : 0 < b)
    (h : ∀ x y, b*(‖x‖^2+‖y‖^2) ≤ energy A x y) {u : Vec2} (hu : u ≠ 0) :
    ‖star u ⬝ᵥ A⁻¹ *ᵥ u‖ ≤ sqLen u / b := by
  let v := A⁻¹ *ᵥ u
  have he : A *ᵥ v = u := by
    rw [show v = A⁻¹ *ᵥ u from rfl,mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),one_mulVec]
  have hp : 0 < star u ⬝ᵥ v := hA.inv.dotProduct_mulVec_pos hu
  have hpos := norm_pos_iff.mpr hp.ne'
  have hv : b * sqLen v ≤ ‖star u ⬝ᵥ v‖ := by
    have hr := h (v 0) (v 1)
    rw [← vec_energy,he] at hr
    apply hr.trans
    have hstar : star (star v ⬝ᵥ u) = star u ⬝ᵥ v := by
      rw [star_dotProduct,star_star]
    exact (Complex.re_le_norm _).trans (by rw [← hstar,norm_star])
  have h0 : 0 ≤ sqLen u := by unfold sqLen; positivity
  have h1 := mul_le_mul_of_nonneg_left hv h0
  have h2 := mul_le_mul_of_nonneg_left (cauchy2 u v) hb.le
  rw [le_div_iff₀ hb]
  apply le_of_mul_le_mul_left _ hpos
  change ‖star u ⬝ᵥ v‖*(‖star u ⬝ᵥ v‖*b) ≤ ‖star u ⬝ᵥ v‖*sqLen u
  linarith only [h1,h2]

end
end Erdos364.ArchRoot
