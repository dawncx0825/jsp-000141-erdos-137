import UpChebPriceMaster
import UpChebPriceRequests
import UpChebMetricFlags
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



open Filter Real Erdos364.CoverField
variable {hζ V U fee D A o}
namespace StageRun
variable (P₀ : Joint.Common E) (z₀ : Fin 2 → 𝓞 E)
    (T : Finset (FinPlace E)) (value det : FinPlace E → ℝ)
    (radius C err gain₀ det₀ : ℝ)
    (rows : Whole m k → Coordinates (2*N) (Whole m k) → E)
    (d : Whole m k → ℕ) (H : Coordinates (2*N) (Whole m k) → Coordinates (2*N) (Whole m k) → 𝓞 E)
    (hi : ∀ i b, IsIntegral ℤ ((d i:E)*rows i b))

set_option quotPrecheck false
local notation "pins" => fun j => packet hζ 1 t (V j)
local notation "b₀" => fun j => (packet hζ 1 t (V j)).B / Erdos364.Stability.degree E
local notation "idx" => i ∘ belowPlace (algebraMap K E)
local notation "g" => scheduled (topRoot (E:=E) hr) a (idx) (2*N) o
local notation "s₀" => (g).scale (fun w => rawGraph w b₀ rows d H) d 1
local notation "bill" => fun v => D5.localBill b₀ rows d H hi o (fl v)
local notation "rows₀" => graphRows rows d H hi

def GraphTrials : Prop :=
  ∃ radius C : ℝ, ∀ ξ ε' : ℝ, 0 < ξ → 0 < ε' →
    ∀ w : ℝ, 1 ≤ w → ∃ R : ℝ, ∀ l : ℕ, ∃ y : ℕ, ∃ᶠ G : ℕ in atTop,
      Staged (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr rows₀ P₀ s₀ T bill radius C ξ ε' err w l G y R

variable {T value det err gain₀ det₀}
variable {K₁ : Type} [Field K₁] [NumberField K₁] [IsGalois ℚ K₁] [Algebra K₁ E]
  (hm : M.Prime) (hg : IntermediateField.adjoin K₁ ({ζ} : Set E) = ⊤) (hu : Up.good K₁ M)
set_option maxHeartbeats 2000000 in
include hm hg hu in
theorem scheduled_trials (hT : baseSupport E a ⊆ T) (hsupp : costSet E M 1 t ⊆ T)
    (he : 0 < err)
    (hv : gain₀ ≤ ∑ v ∈ T, v.place.weight * value v)
    (hd : graphDet det₀ pins s₀ = ∑ v ∈ T, v.place.weight * det v)
    (h : ∀ ε : ℝ, 0 < ε → ∀ v ∈ T, ∃ P : Jets.Prism v.resPrime E, P.Lifts ∧
      LocalBatch v X V U (fl v) rows₀ Sum.inl o P A.m (value v - det v - ε))
    (hz₀ : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0)
    (hc : ∀ i g' y, 0 < y → (cutVal t g' y (V i) : ℝ) = observe t (V i) g' y)
    (hstage : GraphTrials (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr P₀ T err rows d H hi) :
    charge_trials (a:=a) (q:=q) (i:=i) hr hζ V U fee D A rows₀ o P₀ z₀ s₀ det₀ gain₀ err := by
  obtain ⟨ρ,C₀,hh⟩ := hstage
  let w := ∑ v ∈ T, v.place.weight
  have hw : 0 ≤ w := sum_nonneg fun v _ => v.place.weight_pos.le
  let ξ := err/6
  have hx : 0 < ξ := by unfold ξ; positivity
  let ε := ξ/(w+1)
  have hε : 0 < ε := by unfold ε; positivity
  have hm' : w * ε ≤ ξ := by
    have ht : (w+1)*ε = ξ := by
      rw [show ε = ξ/(w+1) from rfl,← mul_div_assoc,mul_comm, mul_div_cancel_right₀ ξ (by positivity : w+1 ≠ 0)]
    linarith only [ht,hε]
  have hcost : w * (ε + ε) + 3*ξ ≤ err := by
    rw [mul_add]
    linarith only [hm',show ξ = err/6 from rfl,he]
  exact master (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr rows₀ P₀ z₀ s₀ hm hg hu hT hsupp
    hx hε hv hd (D5.total b₀ rows d H hi o hr a (algebraMap K E q) (idx) (topRoot (E:=E) hr) T hT)
    hm' hcost (h ε hε) hz₀ hc (hh ξ ε hx hε)
end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.scheduled_trials
