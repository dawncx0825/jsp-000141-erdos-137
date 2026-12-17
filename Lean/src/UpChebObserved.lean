import UpChebTrial
import UpChebEnlarge
import UpSeries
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
  (o : Option J → ℕ) (P : Joint.Common E) (z : Fin 2 → 𝓞 E)

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "Δ" => discount (t:=t) hζ Z (2*N) X U
local notation "ord" => readingOrder (n:=2*N) hζ V U fee D A
local notation "out" => fun j => amounts A.m (U j)



open Filter
variable (s : GraphScale J J) (det rate₀ η : ℝ)
local notation "rx" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L
local notation "valid" => Run.valid (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L z
local notation "pins" => fun j => packet hζ 1 t (V j)
local notation "pout" => fun j => packet hζ 1 t (U j)

local notation "obs" => Run.seen (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L z

theorem calibrated_of_observed (T : Finset (FinPlace E)) (hT : baseSupport E a ⊆ T)
    (hh : ∃ m : ℕ, ∃ᶠ G : ℕ in atTop, ∃ S : Signals J E X Y G, S.widths hζ V fee D m ∧
    Multiplex.Calibrated.Realization P S.κ S.hk ∧
    ∃ (Z : Type) (_ : Fintype Z) (k : ℕ) (c : Fin (k+1) → Run Z S o N)
      (top : Option J → ℝ) (w : Fin (k+1) → ℝ),
      (∀ j, obs (c j)) ∧
      (∀ j, S.κ*(c j).aux.fee ≤ η/4*S.scale) ∧
      let pred := predict (2*N) (Module.finrank ℚ E) (Trace.profile X) pout s
      let d := reduced (2*N) (Module.finrank ℚ E) (Trace.profile X) pout top
      (𝔼 j, (rx (c j)).change P.P) ≤
        (𝔼 j, (pred (S.widthMean-w j) d - pred (S.widthMean-w j) top)) + η ∧
      (𝔼 j, (past hζ t V fee D S.pastMean + w j * ∑ i, ((pins) i).R)) +
        rate₀ - s.flags - graphDet det pins s - η ≤ (𝔼 j, lossOn (rx (c j)) P.P T)) :
    calibrated (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L o P z s det rate₀ η := by
  obtain ⟨m,hm⟩ := hh
  refine ⟨m,hm.mono ?_⟩
  rintro G ⟨S,hS,hc,Z,inst,k,c,top,w,hobs,hm,hcold,hhot⟩
  choose c' hv ha he hl using fun j =>
    Run.enlarge hr hζ V U fee D A L P z (c j) T hT (hobs j)
  refine ⟨S,hS,hc,Z,inst,k,c',top,w,hv,?_,?_,?_⟩
  · intro j
    rw [ha]
    exact hm j
  · simp_rw [he]
    exact hcold
  exact hhot.trans (expect_le_expect fun j _ => hl j)

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.calibrated_of_observed
