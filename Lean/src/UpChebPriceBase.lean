import UpChebPriceRows
import PriceSourceTags
import UpChebRunSupply
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E I Z F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  [DecidableEq I] [Fintype I] [Fintype Z]
  {X Y G n M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : (Whole m k) → Actual E) (fee : (Whole m k) → ℝ)
  (D : ∀ i : (Whole m k), LeafData hζ t X Y (V i) (fee i))
  (A : Arrangement hζ V U fee D)
  (S : Signals (Whole m k) E X Y G)
  (B : Board I (Whole m k) Z E S.env n) (L : I → Coordinates n (Whole m k) → 𝓞 E)
  (o : Option (Whole m k) → ℕ) (d : Z → ℝ) (hs : B.spaced o d)
  (ht : ∀ k i, S.env.Typed (B.c k).I (B.Φ k (Pi.single (.inl i) 1)))
  (T : Finset (FinPlace E)) (aux : Test E S.env) (hp : aux.Pure)
  (fl : FinPlace E → Erdos364.Relative.Flag F)
  (Δ : Idx Z (Whole m k) → ℝ)

set_option Elab.async false
set_option maxHeartbeats 1000000

theorem board_flagged (d₀ : Z → ℝ) (R : ℝ) (top : Option (Whole m k) → ℝ)
    (hd : ∀ i, d i = d₀ i + R) (hb : ∀ i j, B.top i j = d₀ i + top j) (v : FinPlace E) :
    (S.read hζ V U fee D A (commands S B L o d hs ht T aux hp fl Δ)).flagged v =
      alone (boardValues_typed B ht) (hotRows (fl v) L)
        (fun i j => d₀ i + panelDepth top R n (fl v) I j) (S.scheduledPlan hζ V U fee D A aux).test := by
  rw [alone,board_rows B L o d hs ht fl v d₀ R top hd hb]
  simp only [Signals.read,Signals.scheduledPlan,nowPlan,pool,show_catalog,commands]
  ac_rfl

end
end Erdos137.Price
#print axioms Erdos137.Price.board_flagged
