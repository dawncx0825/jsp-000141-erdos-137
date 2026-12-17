import PricePriorEmission
import PricePriorGround
import UpChebPriceUniform
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}

open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {X Y N M G s : ℕ} [NeZero M] [NeZero s] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
  {A : Arrangement hζ V U fee D} {W : WindowPrice.System E}
  (p : Assembly W A G s) {J : Type} [Fintype J] {o : Option (Whole m k) → ℕ}
  (c : Run J p.signals o N) (d₀ : J → ℝ)

set_option maxHeartbeats 1400000 in
theorem Assembly.ready (hs : 0 < p.s)
    (he : c.aux = p.aux (basal (boardValues_typed c.B c.ht) d₀))
    (hj : ∀ j, (c.B.c j).J = p.J)
    (b : J → Whole m k → p.B.J × Fin (Calendar.batch G) → 𝓞 E)
    (hm : ∀ j i, c.B.Φ j (Pi.single (.inl (.inl i)) 1) =
      mix p.B p.F (extraStage p.B p.F p.Y p.A₁) i (b j i))
    {Q : Type} [Finite Q] (g : p.Y₁ → Q)
    (hc : ∀ u w : p.signals.S, p.xmod u.1 = p.xmod w.1 → g u.2 = g w.2 →
      ∀ i j, modO s (boardValues c.B i u j) = modO s (boardValues c.B i w j))
    {v : FinPlace E} (L : ScaledModel v p.signals.κ)
    (hy : Read.tap (up p.T) (fun _ => g) ≤ p.U₁.read L) :
    let T₁ := (p.signals.scheduledPlan hζ V U fee D A c.aux).test
    Ground v c.B.c (boardValues c.B) d₀ p.T s T₁ L ∧
      ∀ W : World L.series, ∀ y, W.Sees (T₁.read L) y →
        ∀ u j g e, 0 < A.orders j g e →
          Emits L W g⁻¹ (c.B.c u).J ((A.m.band e).scale p.signals.κ p.signals.hk)
            (A.orders j g e) p.T (fun n w => c.B.Φ u (Pi.single (.inl (.inl j)) 1) (y n w)) := by
  rw [he]
  constructor
  · exact scheduled_ground hζ V U fee D A p.signals c.B c.ht _ d₀ p.T s v L
      (p.footing_le (boardValues_typed c.B c.ht) d₀ L g hy hc)
  intro W' y h u j σ e h'
  rw [hj u,hm u j]
  exact p.emitted L hs (basal_taps (boardValues_typed c.B c.ht) d₀).pure W' y h σ e j h' (b u j)
end
end Erdos137.Price
#print axioms Erdos137.Price.Assembly.ready
