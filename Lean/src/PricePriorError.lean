import PricePriorApplied
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.Scalar.Frame.Cold.Prior
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
variable [IsGalois ℚ E] [IsTotallyComplex E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
namespace Assembly
variable {hζ V U fee D A} {P : WindowPrice.System E} {N : ℕ} (p : Assembly P A G N)

set_option maxHeartbeats 950000 in
theorem error_bound (v : FinPlace E) (C r₁ r₂ : ℝ)
    (hg : 0 < G) (hs : p.s = ((G:ℝ)^190)⁻¹) (hh : p.B.H = (G:ℝ)^300)
    (he : p.ε + p.δ + (p.F.work.join p.Y).err + 2*r₁ + r₂ ≤ p.B.scale * (C * (G:ℝ)^110)) :
    eps G * priorError hζ v V fee D +
      p.s * (p.errors + r₁ + (r₁ + r₂)) / p.signals.scale ≤
    priorSmall hζ V U fee D A v C G := by
  let a := fun i => trim (p.tracks i) (p.core i)
  have hm := matched_total p.B hζ V U fee D A a p.oldᶜ p.labels p.matched
  have h := prior_small p.B p.F p.Y hζ V U fee D A a p.old v C 0 p.ε p.δ (2*r₁+r₂)
    hg hh (by rw [hm]; linarith only [he])
  rw [matched_debt p.B p.F p.Y hζ V U fee D A a p.old p.labels p.matched,add_zero] at h
  rw [hs,show p.errors + r₁ + (r₁ + r₂) = p.errors + (2*r₁+r₂) by ring]
  exact h

end Assembly
end
end Erdos137.Price
#print axioms Erdos137.Price.Assembly.error_bound
