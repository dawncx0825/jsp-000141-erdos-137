import PriceVol
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace Erdos137.Price.Vol
open Matrix
open scoped Classical
noncomputable section
variable {E I J K N S T : Type} [Field E] [Fintype I] [Fintype J] [Fintype K] [Fintype N]
    [Fintype S] [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq N]
    [DecidableEq S] [DecidableEq T]
    {X : Matrix I J E} {L : Matrix I K E} {M : Matrix K N E}
    {R : Matrix N T E} {Y : Matrix S T E} {x y z : E}

theorem shear {A : Matrix I T E} (h : Vol (fromBlocks X A 0 Y) z)
    (B : Matrix J T E) (C : Matrix I S E) :
    Vol (fromBlocks X (X*B + A + C*Y) 0 Y) z := by
  have h₁ : Vol (fromBlocks (1:Matrix I I E) C 0 (1:Matrix S S E)) 1 := by
    simpa using upper one one C
  have h₂ : Vol (fromBlocks (1:Matrix J J E) B 0 (1:Matrix T T E)) 1 := by
    simpa using upper one one B
  simpa only [fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,
    Matrix.mul_zero,add_zero,zero_add,one_mul,mul_one] using h₁.mul (h.mul h₂)

theorem compose (h : Vol (fromCols X L) x) (hm : Vol M y) (h' : Vol (fromRows R Y) z) :
    Vol (fromBlocks X (L*M*R) 0 Y) (x*y*z) := by
  have hl := upper h (one (I:=S)) 0
  have he : (fromBlocks (fromCols X L) 0 0 (1:Matrix S S E)).submatrix (Equiv.refl (I ⊕ S))
      (Equiv.sumAssoc J K S).symm =
      fromBlocks X (fromCols L (0:Matrix I S E)) 0 (fromCols 0 (1:Matrix S S E)) := by
    ext i j
    cases i <;> rcases j with (j|j|j) <;> rfl
  have hb := hl.reindex (Equiv.refl _) (Equiv.sumAssoc J K S).symm
  rw [he] at hb
  have hx := upper (one (I:=J)) ((upper hm (one (I:=S)) 0).mul h') 0
  simpa only [fromBlocks_multiply,fromBlocks_mul_fromRows,fromCols_mul_fromRows,
    Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
    one_mul,mul_one,Matrix.mul_assoc,mul_assoc] using hb.mul hx

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.compose
