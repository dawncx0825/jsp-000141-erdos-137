import UpChebPriceCharges
import UpChebRequests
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



open Filter Erdos364.CoverField
variable (s : GraphScale J J) (det rate₀ η : ℝ)

variable (R : J → Coordinates (2*N) J → E)
  (j₀ : FinitePlace E → Fin 12)

def chargeConfigured :=
  ∀ (d : J → ℕ) (H : Coordinates (2*N) J → Coordinates (2*N) J → 𝓞 E),
    (∀ i, 0 < d i) → ∀ hi : ∀ i b, IsIntegral ℤ ((d i:E)*R i b),
    let g := scheduled (topRoot (E:=E) hr) a j₀ (2*N) o
    let Q := fun v => rawGraph v (fun i => (packet hζ 1 t (V i)).B/degree E) R d H
    ∀ (P : Joint.Common E) (A : Arrangement hζ V U fee D)
      (η : ℝ), 0 < η →
      charge_trials (a:=a) (q:=q) (i:=i) hr hζ V U fee D A (graphRows R d H hi) o
        P z (g.scale Q d 1) det rate₀ η


theorem configured_of_charges
    (hc : chargeConfigured (a:=a) (q:=q) (i:=i) hr hζ V U fee D o z det rate₀ R j₀) :
    configured (a:=a) (q:=q) (i:=i) hr hζ V U fee D o z det rate₀ R j₀ := by
  intro d H hd hi g Q P A η hη
  have hobs := hc d H hd hi P A η hη
  exact calibrated_charges hr hζ V U fee D A (graphRows R d H hi) o P z
    (g.scale Q d 1) det rate₀ η hobs

end
end Erdos137.Taps.Panel
namespace Erdos137.Up
open NumberField Erdos364.Relative Erdos137.Relative Erdos137.Scalar
open OAI.NumberTheory.Transcendence.Arith Real Module Finset MeasureTheory
open Erdos364.Stability
open scoped Classical
noncomputable section
variable {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field L] [NumberField L] [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
  {r : 𝓞 F} (hr : r^2 = 3) (n : ℕ) (q : E) (i : FinitePlace E → Fin 12)
  (hf : ∀ x : Fin 2 → E, x 0 ≠ 0 → x 1 = x 0*q →
      ∀ v, (mixedFlag n r hr q i v).Fits r v x)
  [IsGalois ℚ E] [IsGalois ℚ L] {M : ℕ} [NeZero M] {ζ : L}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin E ({ζ} : Set L) = ⊤) (hu : Up.good E M)
  {Y Z : ℕ} (hy : 9 ≤ Y)
  {I : Type} [Fintype I] [DecidableEq I] (V U : I → Price.Actual L) (T : ℝ)
  (fee : I → ℝ)
  [IsGalois F E] [IsGalois F L] [IsTotallyComplex L]
  (N : ℕ) (o : Option I → ℕ) (rows : ℕ → I → Frame.Coordinates (2*N) I → L) (det : ℕ → ℝ)
open Filter

def prepareCharges (s : Finset (FinitePlace E)) : Prop :=
  ∀ leaves : ∀ i, LeafData hζ T Y Z (V i) (fee i),
  ∀ (z : Fin 2 → 𝓞 L) (D : ∀ p, LocalPair F L p)
      (X : ∀ v, Selected v (D v.resPrime) z
        (mixedFlag n r hr (algebraMap E L q) (i ∘ belowPlace (algebraMap E L)) v)),
      (z 0:L) ≠ 0 → (z 1:L) = (z 0:L)*algebraMap E L q →
      ∀ B : Finset (FinPlace L), rowSupport (algebraMap E L) s ⊆ B →
      baseSupport L n ⊆ B → Price.costSet L M 1 Y ⊆ B → Price.costSet L M 1 T ⊆ B →
      ∀ᶠ l in atTop, ∃ S : Finset (FinPlace L), B ⊆ S ∧
        Erdos137.Taps.Panel.chargeConfigured (a:=n) (q:=q) (i:=i) hr hζ V U fee leaves o z (det l)
          (localTotal hr n q i hζ (Y:=Y) V U T (2*N) z D X S) (rows l)
          (i ∘ belowPlace (algebraMap E L))



omit [IsGalois ℚ E] in
theorem prepareRuns_of_charges (s : Finset (FinitePlace E))
    (hc : prepareCharges hr n q i hζ (Y:=Y) (Z:=Z) V U T fee N o rows det s) :
    prepareRuns hr n q i hζ (Y:=Y) (Z:=Z) V U T fee N o rows det s := by
  intro leaves z D X hz hq B hr₀ hs h₁ h₂
  filter_upwards [hc leaves z D X hz hq B hr₀ hs h₁ h₂] with l hl
  obtain ⟨S,hS,hs'⟩ := hl
  exact ⟨S,hS,Erdos137.Taps.Panel.configured_of_charges (a:=n) (q:=q) (i:=i)
    hr hζ V U fee leaves o z (det l) _ (rows l) _ hs'⟩

end
end Erdos137.Up
#print axioms Erdos137.Taps.Panel.configured_of_charges
#print axioms Erdos137.Up.prepareRuns_of_charges
