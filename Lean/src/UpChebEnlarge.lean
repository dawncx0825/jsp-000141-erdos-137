import UpChebLoss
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
  {S : Signals J E X Y G}

  (L : GraphIndex J (Coordinates (2*N) J) → Coordinates (2*N) J → 𝓞 E)
  {o : Option J → ℕ} (P : Joint.Common E) (z : Fin 2 → 𝓞 E)

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "Δ" => discount (t:=t) hζ Z (2*N) X U
local notation "ord" => readingOrder (n:=2*N) hζ V U fee D A
local notation "out" => fun j => amounts A.m (U j)


namespace Run
variable (c : Run Z S o N)
local notation "test₀" => c.test (a:=a) (q:=q) (i:=i) (t:=t) hr hζ U L

open Filter
local notation "rx" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L
local notation "val₀" => Run.valid (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L z

def seen : Prop :=
  ∀ᶠ v : FinPlace E in cofinite, normal F v z (algebraMap K E q) →
    ∀ b, b ∈ Set.Ioc (0:ℝ) 1 → Board.marked (R:=S.read hζ V U fee D A test₀) c.B c.d A.m ord v b

def expand (T : Finset (FinPlace E)) : Run Z S o N := {c with T := T}

theorem enlarge (T : Finset (FinPlace E)) (ht : baseSupport E a ⊆ T)
    (hseen : c.seen (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L z) :
    ∃ c' : Run Z S o N, val₀ c' ∧ c'.aux = c.aux ∧
      (rx c').change P.P = (rx c).change P.P ∧ lossOn (rx c) P.P T ≤ (rx c').loss P.P := by
  let H (v : FinPlace E) := regular L v ∧ (normal F v z (algebraMap K E q) →
    ∀ b, b ∈ Set.Ioc (0:ℝ) 1 → Board.marked (R:=S.read hζ V U fee D A test₀) c.B c.d A.m ord v b)
  have hf : {v | ¬ H v}.Finite := (regular_cofinite L).and hseen
  let U₀ := T ∪ hf.toFinset
  have hu : T ⊆ U₀ := subset_union_left
  have hv (v) (h : v ∉ U₀) : H v := by
    by_contra hn
    exact h (mem_union_right T (hf.mem_toFinset.mpr hn))
  let c' := c.expand U₀
  refine ⟨c',⟨ht.trans hu,fun v h => (hv v h).1,fun v h => (hv v h).2⟩,rfl,rfl,?_⟩
  have ha := commands_arranged hζ V U fee D A S c'.B L o c'.d c'.hs c'.ht U₀ c'.aux c'.pure fl Δ
  exact loss_on_le hr P loose (S.markers hζ V U fee D A
    (c'.test (a:=a) (q:=q) (i:=i) (t:=t) hr hζ U L)) c'.B.bundle ha T ht hu

end Run
end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.Run.enlarge
