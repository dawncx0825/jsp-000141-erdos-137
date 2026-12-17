import PricePriorNominal
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G) {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Z → Sector}
  {J : Sector} (F : Group B e H f J) (Y : Stage E F.work.env) (hY : Y.Flat)
variable [IsGalois ℚ E] [IsTotallyComplex E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
variable {ι : Type} (a : ι → Prior.Track E B.env) (s : Finset ι)

omit [IsTotallyComplex E] in
theorem matched_total (g : ↥s ≃ Nominal B hζ V U fee D A)
    (hm : ∀ i : ↥s, Matches B hζ V U fee D A (a i) (g i)) :
    archivedCost a s = markerBudget hζ V fee D B := by
  rw [archivedCost,← nominal_total B hζ V U fee D A,
    ← Equiv.sum_comp g (nominalPrice B hζ V U fee D A),← Finset.sum_attach]
  refine sum_congr rfl fun i _ => ?_
  rw [(hm i).1,(hm i).2.1,(hm i).2.2.2,(B.C _).mass]
  rfl

omit [IsTotallyComplex E] in
theorem matched_inside (g : ↥s ≃ Nominal B hζ V U fee D A)
    (hm : ∀ i : ↥s, Matches B hζ V U fee D A (a i) (g i)) :
    ∀ i ∈ s, Inside B hζ V U fee D A (a i) :=
  fun i hi => matches_inside B hζ V U fee D A (hm ⟨i,hi⟩)

variable [Fintype ι]
omit [IsTotallyComplex E] in
theorem matched_debt (g : ↥(sᶜ) ≃ Nominal B hζ V U fee D A)
    (hm : ∀ i : ↥(sᶜ), Matches B hζ V U fee D A (a i) (g i))
    (b ε δ : ℝ) :
    priorDebt B F Y hζ V U fee D A a s b ε δ =
      ε + δ + (F.work.join Y).err + edgeBill B hζ V U fee D A + b := by
  rw [priorDebt,matched_total B hζ V U fee D A a sᶜ g hm,add_sub_cancel_right]
end
end Erdos137.Price
#print axioms Erdos137.Price.matched_total
#print axioms Erdos137.Price.matched_debt
