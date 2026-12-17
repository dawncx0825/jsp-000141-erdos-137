import PriceNominal
namespace Erdos137.Price
open NumberField Finset MeasureTheory Erdos137.Shift Pair Erdos137.Up Erdos137.Relative
open Erdos137.Scalar Erdos137.Scalar.Frame Module
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
  {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
  (N X : ℕ) {t : ℝ} (U : Whole m k → Actual E)

theorem trace_log (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (n X : ℕ)
    (hx : 1 ≤ (X:ℝ)) :
    galLog 1 X (traceRow (E:=E) n) = (finrank ℚ E:ℝ)*n*(Trace.profile X).B := by
  have he (σ : Gal(E/ℚ)) : first 1 X (traceRow n σ).eval = n*(Trace.profile X).B := by
    change _ = n * (∫ u in (1:ℝ)..X, (Trace.carry u:ℝ)/u)
    rw [first,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hx fun u hu => ?_
    simp only [traceRow,traceTest_eval n (zero_le_one.trans hu.1.le),mul_div_assoc]
  simp only [galLog,he,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank,mul_assoc]

theorem panelMass_eq (hx : 1 ≤ (X:ℝ)) (top : Option (Whole m k) → ℝ) :
    panelMass (t:=t) N X U top =
      (∑ i, (packet hζ 1 t (U i)).B * top (some i)) +
      (finrank ℚ E:ℝ) * ((2*N:ℕ)+1) * (2*N:ℕ) * (Trace.profile X).B * top none := by
  rw [panelMass,trace_log E _ X hx]
  congr 1
  push_cast
  ring
end
end Erdos137.Price
#print axioms Erdos137.Price.panelMass_eq
