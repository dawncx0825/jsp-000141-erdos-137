import UpChebMetricSelected
import UpPolarSelectPaired
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical BigOperators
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


namespace StageRun
open D5 Erdos137.Calibration Erdos137.Scalar.Frame.Polar Clear Erdos137.Shift

variable {Λ σ : Type} [Fintype Λ] [Nonempty Λ] [Fintype σ] [Nonempty σ]
    {steps : Λ → ℕ} {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    {Choices : σ → Type} (allow : ∀ s, Choices s → Prop)
    (b : Whole m k → ℝ) (u : σ → ∀ j, StageRun W A o Z G N (steps j) top R)
    (B : σ → Λ → ℝ) (δ : ℝ)
set_option quotPrecheck false
local notation "q₀" => fun σ x => graphOrder (N:=Coordinates (2*N) (Whole m k))
  (fun i => A.orders i σ x)
local notation "cutoff" => Fintype.card (Parts X Y)
local notation "S₀" => baseSizes E (Coordinates (2*N) (Whole m k)) b
local notation "rank₀" => Fintype.card (Γ)
variable (e₀ : Fin (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) ≃
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))
    (P₀ : ∀ s, Choices s → ∀ j, RowProgram E
      ((u s j).p.signals.env.prod (u s j).A₂) A₃
      ((Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) +
       (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))) Z)

def programGain (s : σ) (x : Choices s) (j : Λ) :=
  rowRate (P₀ s x j).M (fun τ => jointSizes ((S₀) τ ∘ e₀) δ) (B s j)

def programJet (s : σ) (x : Choices s) (j : Λ) :=
  physicalJet A.m q₀ cutoff e₀ (P₀ s x j).M

def programIncome (s : σ) (x : Choices s) (j : Λ) :=
  (u s j).income (P₀ s x j) (W.C.cost (u s j).seedTest)

local notation "g₀" => programGain b u B δ e₀ P₀
local notation "J₀" => programJet u e₀ P₀
local notation "I₁" => programIncome u P₀

variable {Letters State Sites : Type} [Fintype Letters] [Nonempty Letters] [Fintype Sites]
    (child : ℕ → State → State → State → Prop)
    (step : State → Sites → Letters → ℝ) (price₀ : State → Λ → (Sites → Letters) → ℝ)
    (f : State → Λ → ((Sites → Letters) → ℝ) → ℝ)
    (D₀ : ℝ) (k₀ : ℕ) (x₀ : State) (ε : ℝ)
local notation "ext₀" => Extension child step price₀ f D₀ k₀ x₀ ε

/- A single selected candidate is valid for every allowed matrix and every
ordered depth vector. All prefix averages are taken after normalization. -/
set_option maxHeartbeats 2200000 in
theorem select_programs {η ρ ξ : ℝ}
    (hs : ∀ y z, child k₀ x₀ y z →
      score step price₀ f D₀ z ≤ score step price₀ f D₀ y + η + ρ)
    (hR : 0 ≤ R) (he : 0 ≤ ξ) (hξ : Fintype.card Letters*(η+ρ) + ε ≤ ξ/2)
    (hu : ∀ s x, allow s x → ∀ h ∈ orderedBox (rank₀+rank₀) R,
      ext₀ (fun j => I₁ s x j h - mainBill h (g₀ s x j) (J₀ s x j)))
    (hp : ∀ x : ∀ s, Choices s, (∀ s, allow s (x s)) →
      Nonempty (PairData (fun s => g₀ s (x s)) (fun s => J₀ s (x s))
        (fun s j => I₁ s (x s) j (innerPoint (rank₀+rank₀) R)) ext₀ R ξ)) :
    ∃ s, ∀ x, allow s x → ProgramFit b (u s) (B s) δ e₀ (P₀ s x)
      (2*((rank₀+rank₀:ℕ)+2:ℝ)*(6*ξ)) := by
  refine select_paired child step price₀ f D₀ k₀ x₀ ε allow g₀ J₀ I₁ hs hR he hξ ?_ hu hp
  intro s x _ j
  exact income_concave (u s j) (P₀ s x j) (g₀ s x j) (J₀ s x j) (W.C.cost (u s j).seedTest)

end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.select_programs
