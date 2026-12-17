import PriceMark
import ScalarDet

namespace Erdos137.Relative
open NumberField Real Scalar Matrix
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical Matrix
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (g : Gal(E/F)) (z : Fin 2 → 𝓞 E) (n : ℕ)

def integralMark : Matrix (Fin 2) (Fin 2) (𝓞 E) :=
  !![twist g (z 0),twist g (z 1);0,1]

theorem mark_clear {q : E} (hq : (z 1:E) = (z 0:E)*q) (a : Bool) (i j : Fin (n+1)) :
    (rho (R:=𝓞 E) n (integralMark g z) i j:E) =
      (twist g (z 0):E)^i.val * rho n (Up.markMatrix q (g,a)) i j := by
  let e := algebraMap (𝓞 E) E
  have he : e.mapMatrix (integralMark g z) =
      !![(twist g (z 0):E),0;0,1] * Up.markMatrix q (g,a) := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [integralMark,e,Up.markMatrix,Matrix.mul_apply,Fin.sum_univ_two]
    change g.symm (z 1:E) = g.symm (z 0:E)*g.symm q
    rw [hq,map_mul]
  change e.mapMatrix (rho (R:=𝓞 E) n (integralMark g z)) i j = _
  rw [rho_map,he,rho_mul,rho_diagonal,Matrix.diagonal_mul]
  simp

end
end Erdos137.Relative
#print axioms Erdos137.Relative.mark_clear
