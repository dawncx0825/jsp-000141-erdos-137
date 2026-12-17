import UpChebSupply
import PricePaidRoad
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Real Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [IsGalois ℚ E] (hF : Module.finrank ℚ F = 2)
  {t : ℝ} (m : Mesh t) (N X : ℕ)

def stair (l : ↥m.s) :=
  if h : l.val < (X:ℝ) then
    let c := currentCell (m.ge _ l.property) h
    cellOrder c.1.val c.2
  else 0

def offset (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsGalois ℚ E]
    (g : Gal(E/ℚ)) (l : ↥m.s) :=
  selectedOrder N X ((baseEquiv hF).symm g).2 (m.ge _ l.property) 0

theorem selected_formula {u : ℝ} (hu : 1 ≤ u) (hx : u < (X:ℝ)) (β : Bool)
    (j : Fin (2*N+1)) :
    selectedOrder N X β hu j = selectedOrder N X β hu 0 +
      j.val * (if β then cellOrder (currentCell hu hx).1.val (currentCell hu hx).2 else 0) := by
  let c := currentCell hu hx
  let b := if β then cellOrder c.1.val c.2 else 0
  have hb : b ≤ 2*(c.1.val%9) := by
    unfold b
    split
    · exact cell_order_le (mem_Ico.mp c.1.property).1 _
    exact Nat.zero_le _
  unfold selectedOrder
  rw [dite_eq_left hx]
  change clipped N (c.1.val%9) b N N j = clipped N (c.1.val%9) b N N 0 + j.val*b
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_add,Nat.cast_mul,clipped_final _ _ _ hb,clipped_final _ _ _ hb]
  simp only [order,centered,Fin.val_zero,Nat.cast_zero]
  ring

theorem selected_all (g : Gal(E/ℚ)) (l : ↥m.s) (j : Fin (2*N+1)) :
    selectedOrder N X ((baseEquiv hF).symm g).2 (m.ge _ l.property) j =
      offset hF m N X E g l +
      j.val * (if ((baseEquiv hF).symm g).2 then stair m X l else 0) := by
  unfold offset stair
  by_cases hx : l.val < (X:ℝ)
  · rw [dite_eq_left hx]
    exact selected_formula _ _ _ hx _ _
  simp [hx,selectedOrder]

theorem selected_true (g : Gal(E/F)) (l : ↥m.s) (j : Fin (2*N+1)) :
    selectedOrder N X true (m.ge _ l.property) j =
      indexOrder m (offset hF m N X E) (stair m X) (2*N) g l j := by
  unfold indexOrder
  rw [← baseEquiv_true hF g]
  simpa only [Equiv.symm_apply_apply,ite_true,indexOrder]
    using selected_all hF m N X (baseEquiv hF (g,true)) l j

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.selected_all
#print axioms Erdos137.Taps.Panel.selected_true
