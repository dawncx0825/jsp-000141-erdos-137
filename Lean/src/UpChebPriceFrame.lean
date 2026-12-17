import UpChebPriceSplit
import UpReserveFoot
import UpChebPricePhysical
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
variable {E F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  {K : Type} [Field K] [NumberField K] [Algebra K E] {r : 𝓞 F} (hr : r^2=3)
  {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  {X Y N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
  (D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j))
  (A : Arrangement hζ V U fee D)
  (v : FinPlace E) {P : Jets.Prism v.resPrime E}
  (L : GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) → Coordinates (2*N) (Whole m k) → 𝓞 E)
  (o : Option (Whole m k) → ℕ)
local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2*N) (Whole m k)


open Filter Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
variable {G s : ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}
variable {hζ V U fee D A o}

def graphBasis {J : Type} [DecidableEq J] (i : GraphIndex J (Coordinates (2*N) J)) :
    (GraphIndex J (Coordinates (2*N) J) ⊕ Coordinates (2*N) J) → 𝓞 E :=
  Pi.single (.inl i) 1

structure StageRun (W : WindowPrice.System E) (A : Arrangement hζ V U fee D)
    (o : Option (Whole m k) → ℕ) (Z : Type) [Fintype Z]
    (G N s : ℕ) (top : Option (Whole m k) → ℝ) (R : ℝ) where
  p : Assembly W A G s
  B : Board (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (Whole m k) Z E
    p.signals.env (2*N)
  ht : ∀ j l, p.signals.env.Typed (B.c j).I (B.Φ j (graphBasis l))
  d : Z → ℝ
  near : ∀ j l, B.top j l = d j + top l
  pos : ∀ j, 0 ≤ d j
  cap : ∀ j, d j + R ≤ p.T
  pace : Pace o top R 1
  places : Finset (FinPlace E)
  scale : 0 < p.s
  aligned : ∀ j, (B.c j).J = p.J
  mass : (∑ j, (B.c j).J.mass) = p.signals.scale
  b : Z → Whole m k → p.B.J × Fin (Calendar.batch G) → 𝓞 E
  mixes : ∀ j l, B.Φ j (graphBasis (.inl l)) =
    mix p.B p.F (extraStage p.B p.F p.Y p.A₁) l (b j l)
  Y₂ : Type
  [finY₂ : Finite Y₂]
  [neY₂ : Nonempty Y₂]
  A₂ : Env Y₂
  base : Test E A₂
  pure : base.Pure
  z : Z → Y₂ → (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕
    Coordinates (2*N) (Whole m k)) → 𝓞 E
  hz : ∀ j, A₂.Typed (B.c j).I (z j)

attribute [instance] StageRun.finY₂ StageRun.neY₂
namespace StageRun
variable (u : StageRun W A o Z G N s top R)

omit [IsTotallyComplex E] in
theorem spaced : u.B.spaced o (fun j => u.d j + R) := by
  constructor
  · intro j l
    rw [u.near]
    linarith only [u.pace.hi l]
  intro j l n h
  rw [u.near,u.near]
  linarith only [u.pace.spaced l n h]

omit [IsTotallyComplex E] in
theorem lifted : high u.p.signals (fun j => u.d j + R) u.p.e := by
  refine ⟨u.p.small,fun l n h => ⟨(u.p.levels l n h).1,fun j => ?_⟩⟩
  apply le_of_mul_le_mul_left _ u.scale
  refine le_trans ?_ (u.p.levels l n h).2
  rw [levelTop,levelTop,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (u.cap j) u.scale.le) (by positivity)

def c : Run Z u.p.signals o N where
  B := u.B
  d := fun j => u.d j + R
  hs := u.spaced
  ht := u.ht
  T := u.places
  aux := u.p.aux (basal (boardValues_typed u.B u.ht) u.d)
  pure := u.p.pure (basal_taps _ _).pure
  e := u.p.e
  height := u.lifted

def reserve := u.base + footing u.hz u.d u.p.T s

omit [IsTotallyComplex E] in
theorem reserve_pure : u.reserve.Pure :=
  (Test.all_add ..).mpr ⟨u.pure,(footing_taps _ _ _ _).pure⟩

omit [IsTotallyComplex E] in
theorem grounded (v : FinPlace E) (L₀ : ScaledModel v u.p.signals.κ) :
    Ground v u.B.c u.z u.d u.p.T s u.reserve L₀ := by
  refine ground_of_footing u.hz u.d u.p.T s L₀ u.reserve ?_
  rw [reserve,Test.read_add]
  exact le_sup_right

theorem seen (z : Fin 2 → 𝓞 E) :
    Run.seen (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L z u.c :=
  Assembly.seen (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L z u.p u.c u.d rfl
    u.aligned u.b u.mixes u.lifted u.cap u.scale

def gap (n : ℕ) (v : FinPlace E) :=
  prefixGap W v u.p.signals.κ u.p.signals.scale u.reserve u.hz u.d u.p.T s n

def blend (f : Flag F) :=
  mixed (boardValues_typed u.B u.ht) u.hz (hotRows f L)
    (fun j l => u.d j + panelDepth top R (2*N) f (I₀) l)
    (u.p.signals.scheduledPlan hζ V U fee D A u.c.aux).test u.reserve

local notation "rx" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L u.c
def cold (v : FinPlace E) :=
  coldGap W u.p.signals.scale u.reserve (u.blend L (fl v)) ((rx).cold W)
    (panelMass (t:=t) N X U top)
end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.seen
#print axioms Erdos137.Price.StageRun.grounded
