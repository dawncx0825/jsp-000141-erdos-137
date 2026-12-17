import ScalarSplitFrame
import GeomPull

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Scalar NumberField Real Finset
open scoped Classical Matrix
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def markMatrix (q : E) (x : Gal(E/F) × Bool) : Matrix (Fin 2) (Fin 2) E :=
  !![1,x.1.symm q;0,1]

theorem mark_det (q : E) (x : Gal(E/F) × Bool) : (markMatrix q x).det = 1 := by
  simp [markMatrix,Matrix.det_fin_two]

theorem mark_one (q : E) (v : InfinitePlace E) (x : Gal(E/F) × Bool) :
    ‖(v.embedding.mapMatrix (markMatrix q x)).det‖ = 1 := by
  rw [← RingHom.map_det,mark_det,map_one,norm_one]

def marksLog (u q : E) (v : InfinitePlace E) (x : Gal(E/F) × Bool) :=
  log (splitSq (v.embedding u) (Frame.root u v) 1 (v.embedding (x.1.symm q))) / 2

theorem marked_length {u : E} (hu : u^2 = 3) (q : E) (v : InfinitePlace E)
    (x : Gal(E/F) × Bool) :
    let R := v.embedding.mapMatrix (markMatrix q x) * Frame.split u v
    ‖R 0 0‖^2 + ‖R 0 1‖^2 = exp (2*marksLog u q v x) := by
  intro R
  let y := v.embedding (x.1.symm q)
  let b := Frame.root u v
  have h₁ : R 0 0 = y - (v.embedding u - b)*1 := by
    unfold R
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    change v.embedding 1 * (b-v.embedding u) + y*1 = _
    rw [map_one]
    ring
  have h₂ : R 0 1 = b*1-y := by
    unfold R
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    change v.embedding 1 * b + y*(-1) = _
    rw [map_one]
    ring
  have hne : b*1-y ≠ 0 ∨ y-(v.embedding u-b)*1 ≠ 0 := by
    by_contra! h
    have hh : 2*b = v.embedding u := by linear_combination h.2 + h.1
    have hq : b^2 - v.embedding u*b+1 = 0 := Frame.root_eq hu v
    have he : (v.embedding u)^2=3 := by rw [← map_pow,hu,map_ofNat]
    rw [← hh] at hq he
    have : (1:ℂ) = 0 := by linear_combination 4*hq+he
    exact one_ne_zero this
  rw [h₁,h₂,marksLog,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.exp_log]
  · rfl
  change 0 < ‖y - (v.embedding u-b)*1‖^2 + ‖b*1-y‖^2
  rcases hne with h|h <;> positivity

end
end Erdos137.Up
#print axioms Erdos137.Up.marked_length
