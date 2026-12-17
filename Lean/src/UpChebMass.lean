import UpChebPositive
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Real Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [IsGalois ℚ E] (hF : Module.finrank ℚ F = 2)
  {t : ℝ} (m : Mesh t) (N X : ℕ)

def bySlot (g : Gal(E/ℚ)) (l : ↥m.s) :=
  selectedOrder N X ((baseEquiv hF).symm g).2 (m.ge _ l.property)

def principalRate (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [IsGalois ℚ E] :=
  allRate m (offset hF m N X E) E+((2*N:ℕ):ℝ)*halfRate m (stair m X) E Gal(E/F)

theorem bySlot_sum (g : Gal(E/ℚ)) (l : ↥m.s) :
    (∑ i, (bySlot hF m N X g l i:ℝ)) =
    ((2*N:ℕ)+1:ℝ)*((offset hF m N X E g l:ℝ) + N *
      (if ((baseEquiv hF).symm g).2 then (stair m X l:ℝ) else 0)) := by
  have hs : ∑ i : Fin (2*N+1), (i.val:ℝ) = ((2*N:ℕ):ℝ)*(((2*N:ℕ):ℝ)+1)/2 :=
    (Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)) _).trans (sum_first _)
  simp only [bySlot,selected_all hF,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul]
  rw [hs]
  push_cast
  ring

theorem mark_sum (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [IsGalois ℚ E] (r : ℝ) :
    (∑ g : Gal(E/ℚ), if ((baseEquiv hF).symm g).2 then r else 0) =
    (Fintype.card Gal(E/F):ℝ)*r := by
  rw [← Equiv.sum_comp (baseEquiv (E:=E) hF)]
  simp [Fintype.sum_prod_type,Fintype.sum_bool]

theorem principal_total (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [IsGalois ℚ E] :
    (∑ g : Gal(E/ℚ), ∑ l, (∑ j, (bySlot hF m N X g l j:ℝ)) * (m.band l).width) =
      Fintype.card Gal(E/ℚ) * (((2*N:ℕ):ℝ)+1) * principalRate hF m N X E := by
  simp only [bySlot_sum, mul_assoc, add_mul _ _ (Band.width _), sum_add_distrib, ← mul_sum]
  unfold principalRate allRate halfRate nominal
  rw [← sum_div]
  have he : (Fintype.card Gal(E/ℚ):ℝ) ≠ 0 := by positivity
  rw [sum_comm (f:=fun g l => (if ((baseEquiv hF).symm g).2 then (stair m X l:ℝ)
    else 0)*(m.band l).width)]
  simp only [← sum_mul,mark_sum,mul_assoc,← mul_sum]
  push_cast
  field_simp

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.principal_total
