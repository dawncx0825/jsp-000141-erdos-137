import GeomNodeLetters
import UpStrictIterate
noncomputable section
namespace Erdos137.Relative.Hermite.Node
open Finset MvPolynomial Filter
open scoped Classical Topology
variable {I α J : Type} [Fintype I] [Fintype J] (N : Node I)

def trial (Z : Mat I) (u h : Vec I) (n : ℕ) : Vec I :=
  N.iterate Z (u+h+run Z (bar h)) n

def reply (Z : Mat I) (u h : Vec I) (n : ℕ) : Vec I :=
  bar h - run N.C (N.trial Z u h n)

def transferAt (Z : Mat I) (u h : Vec I) (n : ℕ) : Vec I :=
  u + h + run Z (N.reply Z u h n)

variable (z : α → ℂ) (U L : Mat I) (Z : I → I → Pol α) (d : I → Pol α) (n : ℕ)
  (h v : J → Vec I) (x y : Vec I) (a : Vec J)
  (hh : constants (α := α) y = gather (constants a) h)
  (hv : constants (α := α) (bar y) = gather (constants a) v)

omit [Fintype I] in
theorem eval_incoming : evalMat z (incoming d Z) = rotate (evalVec z d) (evalMat z Z) := by
  funext i k
  simp [evalMat,incoming,rotate,evalVec]

theorem eval_signal :
    evalVec z (signal d L (constants x)) = phase (evalVec z d) (run L x) := by
  have e := evalVec_prod z (matrix L) (constants x)
  rw [evalVec_constants,evalMat_matrix] at e
  rw [← e]
  funext i
  simp [evalVec,signal,phase]

theorem eval_transfer (u : I → Pol α) :
    evalVec z (N.approx Z u y n) =
      N.transferAt (evalMat z Z) (evalVec z u) y n := by
  simp only [approx,transferAt,reply,trial,evalVec_add,evalVec_sub,evalVec_constants,
    evalVec_prod,eval_loop,evalMat_matrix]

theorem eval_reply (u : I → Pol α) :
    evalVec z (N.response Z n u (constants y) (constants (bar y))) =
      N.reply (evalMat z Z) (evalVec z u) y n := by
  simp only [response,reply,trial,evalVec_add,evalVec_sub,evalVec_constants,evalVec_prod,
    eval_loop,evalMat_matrix]

omit [Fintype I] in
theorem eval_const (i : I) : eval z (constants x i) = x i := by simp [constants]

include hh hv in
theorem eval_active (k : I) :
    run U y k +
      (∑ j, eval z (N.side U (incoming d Z) n (h j) (v j) k) * a j) +
      ∑ i, eval z (N.transmitted U L Z d n k i) * x i =
    run U (N.transferAt (rotate (evalVec z d) (evalMat z Z))
      (phase (evalVec z d) (run L x)) y n) k := by
  rw [← eval_incoming,← eval_signal,← eval_transfer]
  have ht := congrArg (eval z) (N.active U L Z n d (constants x) (constants a) h v y hh hv k)
  simp only [map_add,map_sum,map_mul,eval_const] at ht
  have he (w : I → Pol α) :
      eval z (prodVec (matrix U) w k) = run U (evalVec z w) k := by
    exact congrFun ((evalVec_prod z (matrix U) w).trans (by rw [evalMat_matrix])) k
  rw [he,he] at ht
  simpa only [evalVec_constants] using ht.symm

include hh hv in
theorem eval_idle (row : I → Pol α) :
    (∑ j, eval z (dormant d row (N.letter (incoming d Z) n (h j) (v j))) * a j) +
      ∑ i, eval z (dormant d row (N.drive (incoming d Z) n (source d L i))) * x i =
    ∑ i, eval z (row i) * evalVec z d i *
      N.reply (rotate (evalVec z d) (evalMat z Z))
        (phase (evalVec z d) (run L x)) y n i := by
  have ht := congrArg (eval z) (N.idle L (incoming d Z) n d (constants x) row
    (constants a) h v)
  rw [← hh,← hv] at ht
  simp only [map_add,map_sum,map_mul,eval_const] at ht
  rw [← ht,← eval_incoming,← eval_signal,← eval_reply,dormant,map_sum]
  simp only [evalVec,map_mul]

end Erdos137.Relative.Hermite.Node
#print axioms Erdos137.Relative.Hermite.Node.eval_active
#print axioms Erdos137.Relative.Hermite.Node.eval_idle
