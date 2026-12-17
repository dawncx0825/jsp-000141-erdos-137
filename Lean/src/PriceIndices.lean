import PriceVol
namespace Erdos137.Price.Vol
open Matrix
open scoped Classical
noncomputable section
variable {E A B : Type} [Field E] {X : Matrix A B E} {x y : E}

theorem index_change {u v : Fintype B} {s t : DecidableEq B}
    (h : @Vol E A B _ u s X x) : @Vol E A B _ v t X x := by
  rw [Subsingleton.elim v u,Subsingleton.elim t s]
  exact h

theorem unique {u v : Fintype B} {s t : DecidableEq B}
    (h : @Vol E A B _ u s X x) (g : @Vol E A B _ v t X y) : x = y := by
  rw [Subsingleton.elim v u,Subsingleton.elim t s] at g
  let _ := u
  let _ := s
  exact h.uniq g

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.unique
