import PricePriorSignals
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {M X Z : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (v : FinPlace E)
  {I : Type} [Fintype I] {t : ℝ} (V : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  {G : ℕ} (S : Signals I E X Z G)

def priorRate := ∑ i, ∑ l, atPlace hζ 1 t ((D i).V l) v.mathlib / portion l

def priorError := ∑ i, ∑ l, |atPlace hζ 1 t ((D i).V l) v.mathlib / portion l|

theorem marker_lower :
    S.scale * (priorRate hζ v V fee D - eps G * priorError hζ v V fee D) ≤
      markerSaving hζ v V fee D S := by
  let a := fun i l => atPlace hζ 1 t ((D i).V l) v.mathlib / portion l
  have h : S.scale * (priorRate hζ v V fee D - eps G * priorError hζ v V fee D) =
      ∑ j : MarkIndex S.J I X Z, S.ω₀ * batch G * (a j.2.1 j.2.2 - eps G * |a j.2.1 j.2.2|) := by
    rw [Signals.scale,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
      sum_sub_distrib,a,priorRate,priorError]
    ring
  rw [h,markerSaving]
  refine sum_le_sum fun j _ => ?_
  change _ ≤ S.ω j * batch G * a j.2.1 j.2.2
  have he := mul_le_mul_of_nonneg_right (S.dev j) (abs_nonneg (a j.2.1 j.2.2))
  rw [← abs_mul] at he
  have hneg := (abs_le.mp he).1
  linarith only [mul_le_mul_of_nonneg_right hneg (Nat.cast_nonneg (α:=ℝ) (batch G))]

theorem entry_scaled {J : Sector} (hj : J.mass = S.ω₀) (k : ℕ) :
    entrySaving (t:=t) hζ v V S J k =
      S.scale * ((∑ i, (packet hζ 1 t (V i)).R) * (k * log v.resPrime.val)) := by
  simp only [entrySaving,Signals.scale,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,hj]
end
end Erdos137.Price
#print axioms Erdos137.Price.marker_lower
#print axioms Erdos137.Price.entry_scaled
