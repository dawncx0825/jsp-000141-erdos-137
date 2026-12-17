import UpChebPriceMaster
import UpJetGridChoice
import UpJetGridRun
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
variable (u : StageRun W A o Z G N s top R)
local notation "rx" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L u.c
variable (P₀ : Joint.Common E) (z₀ : Fin 2 → 𝓞 E)
    (s₀ : GraphScale (Whole m k) (Whole m k))
    (T : Finset (FinPlace E))
    (value det bill : FinPlace E → ℝ)
    (radius C ξ ε ε' η err gain₀ det₀ w : ℝ)
local notation "read₀" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L
local notation "seen₀" => Run.seen (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L z₀
local notation "pout" => fun j => packet hζ 1 t (U j)
local notation "pins" => fun j => packet hζ 1 t (V j)
open Real

open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Calibration.Edge
set_option linter.unusedSectionVars false

/-- The data to be supplied at one selected time with a fixed list of old bands. -/
def atTime (l G y : ℕ) (R : ℝ) {δ : Type} [Fintype δ] (d : δ → Band)
    (r' : δ → Parts X Y) (θ : ℝ) : Prop :=
    (∑ j, (d j).len) + Fintype.card δ * (log t + 3) ≤ (G:ℝ)^80 ∧
    ∃ S : Signals (Whole m k) E X Y G, S.widths hζ V fee D y ∧
    ∃ (Z : Type) (_ : Fintype Z) (τ : ℕ) (b : ℕ → ℕ)
      (_ : ∀ n, NeZero (b n)) (res : ReserveSteps P₀.P τ T S.κ S.scale ξ b)
      (top : Option (Whole m k) → ℝ)
      (u : ∀ j : Fin (τ+1), StageRun P₀.P A o Z G N (b j) top R),
      (∀ j, (u j).p.signals = S) ∧ Pace o top R w ∧
      (∀ j : Fin (τ+1), b j * (Carry.support T)^l ∣ b (j.val+res.a)) ∧
      (∀ j : Fin (τ+1), log (b j) ≤ radius * (G:ℝ)^40) ∧
      (∀ j : Fin (τ+1), ∀ v : FinPlace E, v ∉ T → v.abv (b j) = 1) ∧
      (∀ j, Nonempty ((u j).Budget C)) ∧
      (∀ j, Nonempty (u j).Input) ∧
      (∀ j, Nonempty (OldLayout hζ V U fee D A d r' θ (u j).p)) ∧
      (∀ j, ∀ v ∈ T, res.gap j v = (u j).gap (b (j.val+res.a)) v) ∧
      (∀ v ∈ T, (𝔼 j, cold (a:=a) (q:=q) (i:=i) hr L (u j) v) ≤ bill v + ε') ∧
      (∀ j, S.κ*(u j).c.aux.fee ≤ err/4*S.scale) ∧
      let pred := predict (2*N) (Module.finrank ℚ E) (Trace.profile X) pout s₀
      let d := reduced (2*N) (Module.finrank ℚ E) (Trace.profile X) pout top
      (𝔼 j, (read₀ (u j).c).change P₀.P) ≤
        (𝔼 j : Fin (τ+1), (pred (S.widthMean-log (b j)) d -
          pred (S.widthMean-log (b j)) top)) + err

variable {m₁ f₁ k₁ : ℕ} {D₀ B₀ η : ℝ} {p : Option (Fin k₁) → Nat.Primes}
  (l y : ℕ)
set_option quotPrecheck false
local notation "size₀" => G*(m₁+f₁)
local notation "ix" => Erdos137.Calibration.Edge.candidate G m₁ f₁
local notation "fx" => Erdos137.Calibration.Edge.filler G m₁ f₁
local notation "P₁" => ((p none).val:ℝ)
local notation "here₀" => atTime (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr L P₀ s₀ T bill radius C ξ ε' err w l G y R

set_option maxHeartbeats 2400000 in
theorem staged_of_grid [NeZero m₁]
    (hG : 4 ≤ G) (hsize : G*(m₁+f₁) ≤ G^4)
    (h : CanPlace univ p η B₀) (hd : η ≤ 1)
    (ht : 1 < t) (hw : log t ≤ (G:ℝ)/2)
    (hs : (G:ℝ)^6 ≤ log (p none).val)
    (width : Fin G → Fin f₁ → ℝ) (hr' : ∀ j i, 0 < width j i ∧ width j i ≤ (G:ℝ)/2)
    (main : Fin G → Fin m₁ → Fin k₁ → ℝ) (fill : Fin G → Fin f₁ → Fin k₁ → ℝ)
    {β : Type} [Finite β]
    (Late : ∀ i : Fin size₀, ({j : Fin size₀ // i < j} → ℝ) → ℝ → Prop)
    (hLate : ∀ i y, ∀ᶠ θ : ℝ in atTop, Late i y θ)
    (δ : Fin G × Fin m₁ → β → Type) [∀ u z, Fintype (δ u z)]
    (d : ∀ u, ({j : Fin size₀ // ix u < j} → ℝ) → ∀ z, δ u z → Band)
    (part : ∀ u z, δ u z → Parts X Y)
    (pick : ∀ x : Fin size₀ → ℝ, (∀ i j, i < j → x i + D₀ ≤ x j) →
      (∀ i, Late i (fun j => x j.val) (-x i)) →
      (∀ j i l, Hits (log (p (some l)).val) η (x (ix (j,i)) - main j i l)) →
      (∀ j i l, Hits (log (p (some l)).val) η (x (fx (j,i)) - fill j i l)) →
      ∀ (s : Fin size₀ → ℕ) (J : Grid G (Fin m₁) t) (Y₁ : Fin size₀ → Band),
        J.U = univ → J.shift = s ∘ ix → J.band = Y₁ ∘ ix →
        J.cover.hi = P₁ * J.cover.lo → (∀ i, Y₁ i ≤ J.cover) →
        (∀ i j, i ≠ j → Disjoint (Y₁ i : Set ℝ) (Y₁ j : Set ℝ)) →
        (∀ i, (Y₁ i).len = table (fun _ (_ : Fin m₁) => log t) width i) →
        (∀ i, P₁^(s i)*(Y₁ i).lo = exp (x i)) →
        (∀ j i, P₁^(s (fx (j,i)))*(Y₁ (fx (j,i))).hi = exp (x (fx (j,i))+width j i)) →
        (∀ u, P₁^(J.shift u)*(J.band u).lo = exp (x (ix u))) →
        ∃ u z, here₀ (d u (fun j => x j.val) z) (part u z) (-x (ix u))) :
    Staged (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr L P₀ s₀ T bill radius C ξ ε' err w l G y R := by
  have : NeZero G := ⟨by omega⟩
  obtain ⟨u,x,z,hx⟩ := fixed_grid (d:=D₀) h hd ht hw ((grid_room hG hsize).trans hs)
    width hr' main fill Late hLate
    (fun u x z => here₀ (d u x z) (part u z)) pick
  obtain ⟨θ,hθ⟩ := hx.exists
  exact ⟨δ u z,inferInstance,d u x z,part u z,hθ.1,hx.mono (fun _ he => he.2)⟩

end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.staged_of_grid
