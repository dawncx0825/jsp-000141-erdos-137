import UpChebOrders
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Real Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [IsGalois ℚ E] (hF : Module.finrank ℚ F = 2)
  {t : ℝ} (m : Mesh t) (N X : ℕ)

theorem nominal_nonnegative (E : Type) [Field E] [NumberField E] (b : ↥m.s → ℕ) :
    0 ≤ nominal m E b := div_nonneg
  (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (m.band i).width_pos.le)
  (Nat.cast_nonneg _)

theorem stair_pos (E : Type) [Field E] [NumberField E] (hX : 9 ≤ X) :
    0 < nominal m E (stair m X) := by
  apply div_pos _ (by positivity)
  let l : ↥m.s := ⟨1,m.start⟩
  have hx : l.val < (X:ℝ) := by
    change (1:ℝ) < X
    exact_mod_cast (show 1 < X by omega)
  have he : stair m X l = 2 := by
    simp [stair,hx,currentCell,cellOrder,l,show (1:ℝ) < X by exact_mod_cast (show 1 < X by omega)]
  refine sum_pos' (fun i _ => mul_nonneg (Nat.cast_nonneg _) (m.band i).width_pos.le)
    ⟨l,mem_univ _,?_⟩
  rw [he]
  exact mul_pos (by norm_num) (m.band l).width_pos

theorem main_pos (hX : 9 ≤ X) (hN : 0 < 2*N) :
    0 < allRate m (offset hF m N X E) E +
      ((2*N:ℕ):ℝ) * halfRate m (stair m X) E Gal(E/F) := by
  apply add_pos_of_nonneg_of_pos
  · exact sum_nonneg fun i _ => nominal_nonnegative m E _
  · exact mul_pos (by exact_mod_cast hN)
      (div_pos (mul_pos (by positivity) (stair_pos m X E hX)) zero_lt_two)

theorem selected_false (g : Gal(E/ℚ))
    (hg : ¬ ∃ x : Gal(E/F), x.restrictScalars ℚ = g)
    (l : ↥m.s) (j : Fin (2*N+1)) :
    selectedOrder N X ((baseEquiv hF).symm g).2 (m.ge _ l.property) j =
      offset hF m N X E g l := by
  rw [selected_all hF]
  have hne : ((baseEquiv hF).symm g).2 ≠ true := by
    intro hx
    refine hg ⟨((baseEquiv hF).symm g).1,?_⟩
    rw [← baseEquiv_true hF,← hx,Prod.mk.eta,Equiv.apply_symm_apply]
  simp [hne]

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.main_pos
#print axioms Erdos137.Taps.Panel.selected_false
