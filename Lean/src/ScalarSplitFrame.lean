import ScalarFlagBill
import GeomMetric
import LocalVolume

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos364 Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith NumberField Real Finset
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {u : E} (hu : u^2=3)

/-- Fixed complex square root convention at each representative
infinite place. Swapping the two roots gives the same norm. -/
def root (u : E) (v : InfinitePlace E) : ℂ := (v.embedding u+Complex.I)/2

def split (u : E) (v : InfinitePlace E) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![root u v-v.embedding u,root u v;1,-1]

def basisRows (j : Fin 12) (v : InfinitePlace E) : Matrix (Fin 2) (Fin 2) ℂ :=
  let f := v.embedding.comp (embed hu)
  !![f (basis j).x,f (basis j).y;f (basis j).u,f (basis j).v]

include hu in
omit [NumberField E] in
theorem root_eq (v : InfinitePlace E) :
    (root u v)^2-v.embedding u*root u v+1=0 := by
  have h : (v.embedding u)^2 = 3 := by rw [← map_pow,hu,map_ofNat]
  unfold root
  linear_combination (Complex.I_sq - h)/4

include hu in
omit [NumberField E] in
theorem split_one (v : InfinitePlace E) : ‖(split u v).det‖ = 1 :=
  split_det (by rw [← map_pow,hu,map_ofNat]) (root_eq hu v)

omit [NumberField E] in
theorem basis_one (j : Fin 12) (v : InfinitePlace E) : ‖(basisRows hu j v).det‖ = 1 := by
  let f := v.embedding.comp (embed hu)
  rw [Matrix.det_fin_two]
  change ‖f (basis j).x*f (basis j).v-f (basis j).y*f (basis j).u‖ = 1
  rw [← map_mul,← map_mul,← map_sub,(basis j).det,map_one,norm_one]

theorem split_length (j : Fin 12) (v : InfinitePlace E) :
    ‖(basisRows hu j v * split u v) 0 0‖^2 +
      ‖(basisRows hu j v * split u v) 0 1‖^2 = exp (2*flagLog u j v) := by
  let x := v.embedding (embed hu (basis j).x)
  let y := v.embedding (embed hu (basis j).y)
  have h₁ : (basisRows hu j v * split u v) 0 0 = y-(v.embedding u-root u v)*x := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    change x*(root u v-v.embedding u)+y*1 = _
    ring
  have h₂ : (basisRows hu j v * split u v) 0 1 = root u v*x-y := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    change x*root u v+y*(-1) = _
    ring
  rw [h₁,h₂,show ‖y-(v.embedding u-root u v)*x‖^2+‖root u v*x-y‖^2 = _
    from flag_norm hu v.embedding (root_eq hu v) j,flagLog,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2),
    Real.exp_nat_mul,← InfinitePlace.norm_embedding_eq]
  have hp : 0 < ‖v.embedding (2+u)‖ := norm_pos_iff.mpr ((map_ne_zero _).mpr
    (left_ne_zero_of_mul_eq_one (plus_unit hu)))
  rw [Real.exp_log hp]

end
end Erdos137.Scalar.Frame
