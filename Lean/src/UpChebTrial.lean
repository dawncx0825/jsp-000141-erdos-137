import UpChebRunSupply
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

def calibrated : Prop :=
  ∃ m : ℕ, ∃ᶠ G : ℕ in atTop, ∃ S : Signals J E X Y G, S.widths hζ V fee D m ∧
    Multiplex.Calibrated.Realization P S.κ S.hk ∧
    ∃ (Z : Type) (_ : Fintype Z) (k : ℕ) (c : Fin (k+1) → Run Z S o N)
      (top : Option J → ℝ) (w : Fin (k+1) → ℝ),
      (∀ j, valid (c j)) ∧
      (∀ j, S.κ*(c j).aux.fee ≤ η/4*S.scale) ∧
      let pred := predict (2*N) (Module.finrank ℚ E) (Trace.profile X) pout s
      let d := reduced (2*N) (Module.finrank ℚ E) (Trace.profile X) pout top
      (𝔼 j, (rx (c j)).change P.P) ≤
        (𝔼 j, (pred (S.widthMean-w j) d - pred (S.widthMean-w j) top)) + η ∧
      (𝔼 j, (past hζ t V fee D S.pastMean + w j * ∑ i, ((pins) i).R)) +
        rate₀ - s.flags - graphDet det pins s - η ≤ (𝔼 j, (rx (c j)).loss P.P)

include h in
set_option maxHeartbeats 1700000 in
theorem trial_of_calibrated (ht : 1 ≤ t) (hX : 9 ≤ X) (hN : 0 < 2*N)
    (hz : (z 0:E) ≠ 0) (hu : (z 1:E) = (z 0:E)*algebraMap K E q)
    (he : ∀ Z' : Type, discount (t:=t) hζ Z' (2*N) X U =
      rate (Z:=Z') A.m (offset hF A.m N X E) (stair A.m X) out F (2*N))
    (hr' : routed hF A.m N X L o ord z out)
    (hη : 0 < η)
    (hc : calibrated (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L o P z s det rate₀ η) :
    Nonempty (Trial hζ t V fee D P.P (2*N) (Trace.profile X) U s det rate₀ η) := by
  obtain ⟨m,hm⟩ := hc
  obtain ⟨G,⟨S,hw,hc,Z,inst,k,c,top,w,hv,hf,hl,hu'⟩,hG⟩ :=
    (hm.and_eventually (Signals.average_fee hζ V U fee D A ht hη m)).exists
  refine ⟨⟨k,fun j => rx (c j),S.widthMean,w,S.pastMean,top,?_,hl,?_,hu'⟩⟩
  · intro j
    exact Run.supply hr hF h hζ V U fee D A L P z (c j) hc hX hN hz hu (he Z) hr' (hv j)
  refine hG S hw k (fun j => (c j).test (a:=a) (q:=q) (i:=i) (t:=t) hr hζ U L) ?_
  intro j
  rw [Run.pay]
  exact hf j

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.trial_of_calibrated
