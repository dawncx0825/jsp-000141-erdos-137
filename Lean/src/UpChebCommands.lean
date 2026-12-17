import UpChebSplitRead
import UpSignals
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E I J Z F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype Z]
  {X Y G n M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : J → Actual E) (fee : J → ℝ)
  (D : ∀ i, LeafData hζ t X Y (V i) (fee i))
  (A : Arrangement hζ V U fee D)
  (S : Signals J E X Y G)
  (B : Board I J Z E S.env n) (L : I → Coordinates n J → 𝓞 E)
  (o : Option J → ℕ) (d : Z → ℝ) (hs : B.spaced o d)
  (ht : ∀ k i, S.env.Typed (B.c k).I (B.Φ k (Pi.single (.inl i) 1)))
  (T : Finset (FinPlace E)) (aux : Test E S.env) (hp : aux.Pure)
  (fl : FinPlace E → Erdos364.Relative.Flag F)
  (Δ : Idx Z J → ℝ)

def commands : S.Commands where
  S₀ := T
  rest := B.diffTest L o d hs ht + aux
  pure := (Test.all_add ..).mpr ⟨B.diff_pure L o d hs ht,hp⟩
  base := Family.taps B.bundle 0
  reduced := Family.taps B.bundle Δ
  localRows v := ∑ i, (B.bundle i).rotated (H fl n v i) (w fl n v i)

local notation "cmd" => commands S B L o d hs ht T aux hp fl Δ
local notation "rd" => S.read hζ V U fee D A cmd

theorem rest_fee : (cmd).rest.fee = aux.fee := by
  change Test.fee (B.diffTest L o d hs ht + aux) = _
  simp [Board.diffTest,Family.taps,Bundle.taps,Test.tap,Cmd.fee]

theorem commands_arranged :
    Family.arranged (S.markers hζ V U fee D A cmd) B.bundle (H fl n) (w fl n) :=
  ⟨rfl,fun _ _ => rfl⟩

theorem commands_fixed (v : FinPlace E) (a : ℝ) :
    Board.fixed (R:=rd) B L d v a := by
  have he : ∃ u : Test E S.env, (rd).neutral = B.diffTest L o d hs ht + u := by
    simp only [Signals.read,Signals.scheduledPlan,nowPlan,pool,show_catalog,commands]
    simp only [add_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨u,hu⟩ := he
  exact Board.fixed_of_split (R:=rd) B L o d hs ht u hu v a

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.rest_fee
#print axioms Erdos137.Taps.Panel.commands_arranged
#print axioms Erdos137.Taps.Panel.commands_fixed
