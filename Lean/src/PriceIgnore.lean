import PriceCompose

namespace Erdos137.Price.Vol
open Matrix
open scoped Classical
noncomputable section
variable {E I J K N S T : Type} [Field E] [Fintype I] [Fintype J] [Fintype K] [Fintype N]
    [Fintype S] [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq N]
    [DecidableEq S] [DecidableEq T]
    {X : Matrix I J E} {L : Matrix I K E} {M : Matrix K N E}
    {R : Matrix N T E} {Y : Matrix S T E} {x y z : E}

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def selector (a : K → A) : Matrix K A E := Matrix.of fun i j => if a i = j then 1 else 0

theorem select (a : K → A) (b : N → B) (M : Matrix A B E) :
    selector a * M * (selector b)ᵀ = M.submatrix a b := by
  ext i j
  simp [selector,Matrix.mul_apply,ite_mul,mul_ite]

theorem ignore (a : K → A) (b : N → B) (M : Matrix A B E)
    (P : Matrix I A E) (Q : Matrix B T E) (C : Matrix J A E) (D : Matrix B S E)
    (hP : P = X*C + L*selector a) (hQ : Q = (selector b)ᵀ*R + D*Y)
    (h : Vol (fromCols X L) x) (hm : Vol (M.submatrix a b) y)
    (h' : Vol (fromRows R Y) z) :
    Vol (fromBlocks X (P*M*Q) 0 Y) (x*y*z) := by
  have ha : P*M*Q = X*(C*M*Q) + L*M.submatrix a b*R + (L*selector a*M*D)*Y := by
    rw [hP,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc X C M,Matrix.mul_assoc X (C*M) Q,
      Matrix.mul_assoc L (selector a) M,Matrix.mul_assoc L (selector a*M) Q]
    rw [hQ,← select a b M]
    simp only [Matrix.mul_add,Matrix.mul_assoc,add_assoc]
  rw [ha]
  exact (compose h hm h').shear _ _

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.ignore
