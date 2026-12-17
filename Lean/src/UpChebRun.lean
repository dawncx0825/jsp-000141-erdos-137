import UpChebMargin
import UpAverageFee
namespace Erdos137.Taps.Panel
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
  (S : Signals J E X Y G)

  (L : GraphIndex J (Coordinates (2*N) J) → Coordinates (2*N) J → 𝓞 E)
  (o : Option J → ℕ) (P : Joint.Common E) (z : Fin 2 → 𝓞 E)

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "Δ" => discount (t:=t) hζ Z (2*N) X U
local notation "ord" => readingOrder (n:=2*N) hζ V U fee D A
local notation "out" => fun j => amounts A.m (U j)


structure Run (Z : Type) [Fintype Z] (S : Signals J E X Y G)
    (o : Option J → ℕ) (N : ℕ) where
  B : Board (GraphIndex J (Coordinates (2*N) J)) J Z E S.env (2*N)
  d : Z → ℝ
  hs : B.spaced o d
  ht : ∀ k i, S.env.Typed (B.c k).I (B.Φ k (Pi.single (.inl i) 1))
  T : Finset (FinPlace E)
  aux : Test E S.env
  pure : aux.Pure
  e : ℝ
  height : high S d e

namespace Run
variable {S : Signals J E X Y G} {o : Option J → ℕ} (c : Run Z S o N)

def test := commands S c.B L o c.d c.hs c.ht c.T c.aux c.pure fl Δ

local notation "test₀" => c.test (a:=a) (q:=q) (i:=i) (t:=t) hr hζ U L

theorem pay : (test₀).rest.fee = c.aux.fee :=
  rest_fee S c.B L o c.d c.hs c.ht c.T c.aux c.pure fl Δ

def valid : Prop :=
  baseSupport E a ⊆ c.T ∧ (∀ v ∉ c.T, regular L v) ∧
  ∀ v ∉ c.T, normal F v z (algebraMap K E q) → ∀ b, b ∈ Set.Ioc (0:ℝ) 1 →
    Board.marked (R:=S.read hζ V U fee D A test₀) c.B c.d A.m ord v b

end Run
end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.Run.pay
