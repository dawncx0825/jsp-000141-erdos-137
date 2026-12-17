import UpChebMetricCold
import UpChebMetricRowsTest
import UpPolarDualBill

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open Erdos137.Calibration Clear
open scoped Classical BigOperators
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n : ℕ} {t : ℝ} (d : Mesh t) (q : Gal(E/ℚ) → ↥d.s → I → ℕ) (N : ℕ)
  (s : (E →+* ℂ) → I ⊕ Coordinates n J → ℝ) (δ B : ℝ)
set_option linter.unusedSectionVars false
local notation "Rk" => Fintype.card (I ⊕ Coordinates n J)
variable (e₀ e₁ : Fin (Fintype.card (I ⊕ Coordinates n J)) ≃ (I ⊕ Coordinates n J))
    (M : Matrix
      (Fin (Fintype.card (I ⊕ Coordinates n J) + Fintype.card (I ⊕ Coordinates n J)))
      (Fin (Fintype.card (I ⊕ Coordinates n J) + Fintype.card (I ⊕ Coordinates n J))) (𝓞 E))

/-- The original column order, including the reserve columns of order zero.
The pivot formula retains the whole second half until the heights are chosen. -/
def physicalJet (i : Fin (Rk+Rk)) :=
  ∑ τ, ∑ x, (pivotSum M
    (selectors E (transport e₀ (outerOrder (Coordinates n J) (q τ x)))) N i : ℝ)
    * (d.band x).len

def physicalBill (h : Fin (Rk+Rk) → ℝ) :=
  mainBill h (rowRate M (fun σ => jointSizes (s σ ∘ e₀) δ) B) (physicalJet d q N e₀ M)

theorem placed_bill (a : Bool) (L : Matrix (I ⊕ Coordinates n J) (I ⊕ Coordinates n J) (𝓞 E))
    (key : I ⊕ Coordinates n J → ℕ) (h : Fin (Rk+Rk) → ℝ) :
    physicalBill d q N s δ B e₀ (placed (arrange key) e₀ e₁ a L) h =
      mainBill h (doubledGain s δ B a L key) (doubledJet d q N a L key) := by
  have hg : rowRate (placed (arrange key) e₀ e₁ a L) (fun σ => jointSizes (s σ ∘ e₀) δ) B =
      doubledGain s δ B a L key := by
    change gainFull (placed (arrange key) e₀ e₁ a L) (fun σ => jointSizes (s σ ∘ e₀) δ) B = _
    funext i
    simp only [doubledGain,gainFull,placed_gamma,orderedMatrix,orderedSizes]
  have hj : physicalJet d q N e₀ (placed (arrange key) e₀ e₁ a L) =
      doubledJet d q N a L key := by
    funext i
    simp only [physicalJet,doubledJet,placed_pivot,orderedMatrix]
  rw [physicalBill,hg,hj]

end
end Erdos137.Price.D5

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
variable (rows : Whole m k → Coordinates (2*N) (Whole m k) → E)
    (d : Whole m k → ℕ) (H : Coordinates (2*N) (Whole m k) → Coordinates (2*N) (Whole m k) → 𝓞 E)
    (hi : ∀ i b, IsIntegral ℤ ((d i:E)*rows i b))
    (b : Whole m k → ℝ)
    {Λ : Type} [Fintype Λ] [Nonempty Λ] {steps : Λ → ℕ}
    (u : ∀ j, StageRun W A o Z G N (steps j) top R) (B base : Λ → ℝ)
    (δ : ℝ)
set_option quotPrecheck false
local notation "rows₀" => graphRows rows d H hi
local notation "q₀" => fun σ x => graphOrder (N:=Coordinates (2*N) (Whole m k))
  (fun i => A.orders i σ x)
local notation "cutoff" => Fintype.card (Parts X Y)
local notation "S₀" => baseSizes E (Coordinates (2*N) (Whole m k)) b
local notation "rank₀" => Fintype.card (Γ)
local notation "km" => hotKey o (I₀) (2*N)
local notation "kp" => pureKey (I₀) (2*N) o
local notation "fm" => Matrix.of (hotRows (fl v) rows₀)
local notation "fp" => pureMatrix rows₀
local notation "sel" => serialWeight A.m rows₀ o q₀ cutoff

variable {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
  (e₀ e₁ : Fin (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) ≃
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))
local notation "Programs" => ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂)
  A₃ (rank₀+rank₀) Z

/-- Selection controls the average for one common depth vector. The seed
and reserve expenses are both measured before division by the signal scale. -/
def ProgramFit (P₀ : Programs) (ε : ℝ) : Prop :=
  ∀ h ∈ orderedBox (rank₀+rank₀) R,
    |(𝔼 j, physicalBill A.m q₀ cutoff S₀ δ (B j) e₀ (P₀ j).M h) -
     (𝔼 j, (u j).income (P₀ j) (W.C.cost (u j).seedTest) h)| ≤ ε

set_option maxHeartbeats 3000000 in
theorem cold_selected (Pm Pp : Programs) {c ε : ℝ}
    (hx : 1 ≤ (X:ℝ)) (ho : Function.Injective o)
    (hb : ∀ j, 0 ≤ b j) (hp : Pace o top R c) (hw : ((2*N:ℕ):ℝ)/2*(fl v).w ≤ c)
    (hδ : 0 < δ)
    (hl : ∀ σ x k, LinearIndependent E (fun i : Live ((q₀) σ x) (k+1) =>
      graphField rows d H hi i.val))
    (hd : pureBeta A.m cutoff o (graphField rows d H hi) q₀ =
      budgetB (Module.finrank ℚ E) (2*N) (Trace.profile X) (fun i => packet hζ 1 t (U i)))
    (am : ∀ j, Aligned (Pm j) (arrange km) e₀ e₁ true fm
      (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    (ap : ∀ j, Aligned (Pp j) (arrange kp) e₀ e₁ false fp
      (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    (hm : ProgramFit b u B δ e₀ Pm ε) (hpure : ProgramFit b u B δ e₀ Pp ε) :
    (𝔼 j, cold (a:=a) (q:=q) (i:=i) hr rows₀ (u j) v) ≤
      D5.localBill b rows d H hi o (fl v) + (2*ε + massError E δ R rank₀) := by
  have hR : 0 ≤ R := by linarith only [hp.nn,hp.lo none,hp.hi none]
  refine cold_reflected (a:=a) (q:=q) (i:=i) (ε:=ε) hr v rows d H hi b u B
    (fun j => W.C.cost (u j).seedTest) δ hx ho hb hp hw hδ hl hd ?_ ?_
  · have h := hm (padHeight (hotHeight (N:=N) (fl v) o top R))
      (pad_ordered _ _ hR (ordered_hot o ho hp hw))
    have ma (j : Λ) := (am j).matrix
    have me (j : Λ) := income_mixed rows₀ (u j) (Pm j) e₀ e₁ (fl v) (am j) (W.C.cost (u j).seedTest)
    simp only [ma,placed_bill,me] at h
    exact h
  have h := hpure (padHeight (pureHeight (N:=N) o top R))
    (pad_ordered _ _ hR (ordered_pure o ho hp))
  have pa (j : Λ) := (ap j).matrix
  have pe (j : Λ) := income_plain (a:=a) (q:=q) (i:=i) hr rows₀ (u j) (Pp j) e₀ e₁
    (ap j) (W.C.cost (u j).seedTest)
  simp only [pa,placed_bill,pe] at h
  exact h

end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.D5.placed_bill
#print axioms Erdos137.Price.StageRun.cold_selected
