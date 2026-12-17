import PricePriorNormalize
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

theorem prior_total (s : Finset (FinPlace E)) (hs : costSet E M 1 t ⊆ s) :
    (∑ v ∈ s, v.place.weight * priorRate hζ v V fee D) =
      ∑ i, ∑ l, (packet hζ 1 t ((D i).V l)).C / portion l := by
  simp only [priorRate,mul_sum,← mul_div_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_div,packet_sum hζ 1 t _ s hs]

theorem prior_normalize [IsTotallyComplex E] {J : Sector} (hj : J.mass = S.ω₀) (k : ℕ)
    {a b : ℝ} (h : markerSaving hζ v V fee D S +
      entrySaving (t:=t) hζ v V S J k - a ≤ b) :
    priorRate hζ v V fee D + (∑ i, (packet hζ 1 t (V i)).R) * (k * log v.resPrime.val) -
      (eps G * priorError hζ v V fee D + a/S.scale) ≤ b/S.scale := by
  rw [entry_scaled hζ v V S hj] at h
  rw [le_div_iff₀' S.scale_pos,mul_sub,mul_add,mul_add,mul_div_cancel₀ _ S.scale_pos.ne']
  linarith only [h,marker_lower hζ v V fee D S]
end
end Erdos137.Price
#print axioms Erdos137.Price.prior_total
#print axioms Erdos137.Price.prior_normalize
