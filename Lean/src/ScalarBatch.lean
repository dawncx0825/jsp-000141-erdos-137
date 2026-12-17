import ScalarChain

/- Each class is changed with a single linear operation, common to all
slots. An exterior lower or upper envelope ensures that an operation
on another class cannot change either the old or the new levels. -/
namespace Erdos137.Scalar
open Module Submodule
noncomputable section
variable {K V S J : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq J]

def batch (up : Bool) (tag : S → J) (L O : S → Submodule K V) (xs : List J) :=
  xs.map (fun j => (up,fun s => if tag s = j then L s else O s))

def directed (up : Bool) (X Y : S → Submodule K V) := if up then X ≤ Y else Y ≤ X

theorem batch_eval (up : Bool) (tag : S → J) (L O X : S → Submodule K V)
    (xs : List J) (hl : directed up X L) (ho : directed up O X) (s : S) :
    (batch up tag L O xs).foldl Chain.move X s =
      if tag s ∈ xs then L s else X s := by
  induction xs generalizing X with
  | nil => simp [batch]
  | cons j xs ih =>
    let Y := Chain.move X (up,fun s => if tag s = j then L s else O s)
    have hy (i : S) : Y i = if tag i = j then L i else X i := by
      unfold directed at hl ho
      unfold Y Chain.move
      cases up <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hl ho ⊢
      · split
        · exact inf_eq_right.mpr (hl i)
        · exact inf_eq_left.mpr (ho i)
      · split
        · exact sup_eq_right.mpr (hl i)
        · exact sup_eq_left.mpr (ho i)
    have hyl : directed up Y L := by
      unfold directed at hl ⊢
      cases up <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;>
        intro i <;> rw [hy] <;> split <;> first | exact le_rfl | exact hl i
    have hoy : directed up O Y := by
      unfold directed at hl ho ⊢
      cases up <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hl ho ⊢ <;>
        intro i <;> rw [hy] <;> split <;>
        first | exact ho i | exact (ho i).trans (hl i) | exact (hl i).trans (ho i)
    change (batch up tag L O xs).foldl Chain.move Y s = _
    rw [ih Y hyl hoy,hy]
    by_cases h : tag s ∈ xs <;> simp [h]

variable [Fintype J] [FiniteDimensional K V]

theorem batch_complete (up : Bool) (tag : S → J) (L O : S → Submodule K V)
    (A : Chain K V S) (hl : directed up A.output L) (ho : directed up O A.output) :
    ((batch up tag L O Finset.univ.toList).foldl Chain.step A).output = L := by
  rw [Chain.run]
  funext s
  rw [batch_eval up tag L O A.output _ hl ho]
  simp

end
end Erdos137.Scalar
