import JSP300.ArchRootFull
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

namespace Erdos364.ArchRoot
open Real Erdos364.Score Finset Matrix
open scoped ComplexConjugate
noncomputable section

variable {ι : Type*} [Fintype ι] {t : ι → ℂ} {n : ℕ} {I : ℂ}

abbrev Herm2 := Matrix (Fin 2) (Fin 2) ℂ

def model (ω : ℂ) : Herm2 := !![1,conj ω;ω,1]

/-- The sum of normalized outer products in split coordinates. -/
def frame (t : ι → ℂ) : Herm2 := fun i j =>
  (↑((2:ℝ)/Fintype.card ι):ℂ) *
    ∑ k, conj (![t k,1] i) * (![t k,1] j) / ↑(1+‖t k‖^2 : ℝ)

theorem frame_eq (ht : ((2:ℝ)/Fintype.card ι) * ∑ i, top (t i) = 1)
    (hb : ((2:ℝ)/Fintype.card ι) * ∑ i, bottom (t i) = 1) :
    frame t = model (frameOff t) := by
  have ht' := congrArg Complex.ofReal ht
  have hb' := congrArg Complex.ofReal hb
  ext i j : 1
  fin_cases i <;> fin_cases j
  · simpa [frame,model,top,Complex.conj_mul'] using ht'
  · simp [frame,model,off,frameOff,show conj (2:ℂ)=2 by rw [show (2:ℂ)=1+1 by ring,map_add,map_one]]
  · simp [frame,model,off,frameOff]
  · simpa [frame,model,bottom] using hb'

theorem full_frame [Nonempty ι] (hc : Fintype.card ι = 12) (ht : Function.Injective t)
    (hi : I^2 = -1) (he : ∀ i, (t i)^12-1 = 2*I*n*(t i)^6) : frame t = 1 := by
  obtain ⟨h1,h2⟩ := full_diagonal hc ht hi he
  rw [frame_eq h1 h2,full_frame_zero hc ht he]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [model]

theorem model_det (ω : ℂ) : (model ω).det = ↑(1-‖ω‖^2 : ℝ) := by
  rw [Matrix.det_fin_two]
  simp [model,Complex.conj_mul']

def energy (A : Herm2) (x y : ℂ) : ℝ :=
  (conj x*(A 0 0*x+A 0 1*y)+conj y*(A 1 0*x+A 1 1*y)).re

theorem energy_lower (ω x y : ℂ) :
    (1-‖ω‖)*(‖x‖^2+‖y‖^2) ≤ energy (model ω) x y := by
  have h1 := (abs_le.mp (Complex.abs_re_le_norm (conj x*(conj ω*y)))).1
  have h2 := (abs_le.mp (Complex.abs_re_le_norm (conj y*(ω*x)))).1
  simp only [norm_mul,Complex.norm_conj] at h1 h2
  have he : energy (model ω) x y = ‖x‖^2+‖y‖^2 +
      (conj x*(conj ω*y)).re + (conj y*(ω*x)).re := by
    change (conj x*(1*x+conj ω*y)+conj y*(ω*x+1*y)).re = _
    rw [one_mul,one_mul,mul_add,mul_add,Complex.conj_mul',Complex.conj_mul']
    simp only [Complex.add_re,← Complex.ofReal_pow,Complex.ofReal_re]
    ring
  rw [he]
  linarith only [h1,h2,mul_nonneg (norm_nonneg ω) (sq_nonneg (‖x‖-‖y‖))]

theorem frame_metric [Nonempty ι] (hn : 1 < n) (hi : I^2 = -1)
    (he : ∀ i, (t i)^12-1 = 2*I*n*(t i)^6)
    (perm : Equiv.Perm ι) (hs : ∀ i, t (perm i) = (star (t i))⁻¹) :
    (frame t).det.re ≤ 1 ∧
    ∀ x y : ℂ, (1-2*exp (-2*h n))*(‖x‖^2+‖y‖^2) ≤ energy (frame t) x y := by
  have hne (i : ι) : t i ≠ 0 := by
    intro hz
    have h := he i
    rw [hz] at h
    norm_num at h
  obtain ⟨h1,h2⟩ := diagonal hne perm hs
  rw [frame_eq h1 h2,model_det,Complex.ofReal_re]
  refine ⟨sub_le_self _ (sq_nonneg _),?_⟩
  intro x y
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (frame_bound hn hi he) 1)
    (by positivity : 0 ≤ ‖x‖^2+‖y‖^2)).trans (energy_lower _ _ _)

end
end Erdos364.ArchRoot
