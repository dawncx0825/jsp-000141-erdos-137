import PricePriorAssembly
import ScalarFrameShadowMix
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
variable {hζ V U fee D A} {P : WindowPrice.System E} {N : ℕ}
  (p : Assembly P A G N) {v : FinPlace E}
  (L : ScaledModel v p.signals.κ)

set_option maxHeartbeats 1400000 in
theorem emitted (hs : 0 < p.s) {Q₁ : Test E p.signals.env} (hq : Q₁.Pure)
    (W : World L.series) (z : W.Val (fun _ => p.signals.S))
    (hz : W.Sees (((p.signals.scheduledPlan hζ V U fee D A (p.aux Q₁)).test).read L) z)
    (g : Gal(E/ℚ)) (l : ↥A.m.s) (i : I) (hi : 0 < A.orders i g l)
    (b : p.B.J × Fin (batch G) → 𝓞 E) :
    Emits L W g⁻¹ p.J ((A.m.band l).scale p.signals.κ p.signals.hk) (A.orders i g l) p.T
      (fun t w => mix p.B p.F (extraStage p.B p.F p.Y p.A₁) i b (z t w)) := by
  have hx : ∀ j, p.T ≤ 1*p.H j :=
    fun j => by rw [one_mul];exact le_of_mul_le_mul_left (p.limit j) hs
  have he (r : Parts X Z) (m : ℕ) (hm : portion r = 1/(2:ℝ)^m) :
      (Calendar.pad G).z ≤ (1-p.e)^m ∧ levelTop p.T m ≤ 1 * p.B.H := by
    obtain ⟨h₁,h₂⟩ := p.levels r m hm
    rw [one_mul]
    refine ⟨h₁,le_of_mul_le_mul_left ?_ hs⟩
    rw [levelTop,mul_left_comm]
    exact h₂
  let Y := extraStage p.B p.F p.Y p.A₁
  have hh := raw_emits p.B p.F Y (extraFlat p.B p.F p.Y p.flatY p.A₁) hζ V U fee D A
    p.hf (p.aux Q₁) (p.pure hq)
    (full_plus p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T p.U₁ Q₁)
    hx p.small he L W z (by rw [Test.scale_one]; exact hz)
  exact emit_sum p.B b (fun j t w => Shadow.vector p.B p.F Y (j.1,i) (z t w) j.2)
    (fun j _ => hh j i g l hi)
end Assembly
end
end Erdos137.Price
#print axioms Erdos137.Price.Assembly.emitted
