import UpChebEnlarge
import UpChebShadowPanel
import UpChebPriceReady
import PricePriorChange
namespace Erdos137.Price
open Erdos137.Taps.Panel Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E J Z F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  [DecidableEq J] [Fintype J] [Fintype Z]
  [IsGalois F E] {K : Type} [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
  [Algebra K E] [IsScalarTower F K E] {r : 𝓞 F} (hr : r^2=3)
  (hF : Module.finrank ℚ F = 2) {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i) {X Y G N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : J → Actual E) (fee : J → ℝ)
  (D : ∀ i, LeafData hζ t X Y (V i) (fee i))
  (A : Arrangement hζ V U fee D)
  {S : Signals J E X Y G}

  (L : GraphIndex J (Coordinates (2*N) J) → Coordinates (2*N) J → 𝓞 E)
  {o : Option J → ℕ} (P : Joint.Common E) (z : Fin 2 → 𝓞 E)


variable {N₀ : ℕ} {W : WindowPrice.System E} (p : Assembly W A G N₀)
  (c : Run Z p.signals o N)

set_option maxHeartbeats 1400000 in
omit [IsGalois F E] [Algebra F K] [IsGalois F K] [IsScalarTower F K E] in
theorem Assembly.seen (d₀ : Z → ℝ)
    (he : c.aux = p.aux (basal (boardValues_typed c.B c.ht) d₀))
    (hj : ∀ j, (c.B.c j).J = p.J)
    (b : Z → J → p.B.J × Fin (Calendar.batch G) → 𝓞 E)
    (hm : ∀ j i, c.B.Φ j (Pi.single (.inl (.inl i)) 1) =
      mix p.B p.F (extraStage p.B p.F p.Y p.A₁) i (b j i))
    (hh : high p.signals c.d p.e) (ht : ∀ j, c.d j ≤ p.T) (hs : 0 < p.s) :
    Run.seen (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L z c := by
  let cmd := c.test (a:=a) (q:=q) (i:=i) (t:=t) hr hζ U L
  have hy : ∃ R : Test E p.signals.env, cmd.rest =
      (show Test E p.signals.env from auxiliary p.B p.F (extraStage p.B p.F p.Y p.A₁)
        (extraFlat p.B p.F p.Y p.flatY p.A₁)) + R := by
    obtain ⟨R,hR⟩ := full_plus p.B p.F p.Y p.flatY 0 p.tracks p.old N₀ p.T p.U₁
      (basal (boardValues_typed c.B c.ht) d₀)
    have hc := he.trans hR
    refine ⟨c.B.diffTest L o c.d c.hs c.ht + (show Test E p.signals.env from R),?_⟩
    change c.B.diffTest L o c.d c.hs c.ht + c.aux = _
    rw [hc]
    exact add_left_comm _ _ _
  refine Filter.Eventually.of_forall fun v _ α ha => ?_
  exact board_marked p.B p.F (extraStage p.B p.F p.Y p.A₁)
    (extraFlat p.B p.F p.Y p.flatY p.A₁) hζ V U fee D A cmd c.B c.d b p.hf hy hj hm
    (fun j i l _ => (ht j).trans (le_of_mul_le_mul_left (p.limit (l.1,i)) hs))
    hh v α ha.1.le
end
end Erdos137.Price
#print axioms Erdos137.Price.Assembly.seen
