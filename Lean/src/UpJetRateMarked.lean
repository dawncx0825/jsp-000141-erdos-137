import UpJetRateEmission
import UpJetRateTotals
import UpJetRateLedger
import UpChebMetricShared
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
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
  {v : FinPlace E} {κ : ℝ}
  (o : Option (Whole m k) → ℕ)
local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2*N) (Whole m k)


open Filter Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
variable {G s : ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}
variable {hζ V U fee D A o}


namespace StageRun
open D5 Erdos137.Calibration Erdos137.Scalar.Frame.Polar
variable (u : StageRun W A o Z G N s top R)

set_option quotPrecheck false
local notation "rk" => Fintype.card (Γ)
local notation "q₀" => fun σ x => graphOrder (N:=Coordinates (2*N) (Whole m k)) (fun j => A.orders j σ x)
local notation "slots₀" => Gal(E/ℚ) × ↥A.m.s

set_option maxHeartbeats 1500000 in
theorem joined_emits {H : ℝ} (hH : H ≤ u.p.T) (L : ScaledModel v κ)
    (W' : World L.series) (x : W'.Val (fun _ => u.p.signals.S × u.Y₂))
    (hx : W'.Sees (u.joined.read L) x) (j : Z) (l : Whole m k)
    (σ : Gal(E/ℚ)) (r : ↥A.m.s) (hl : 0 < A.orders l σ r) :
    Emits L W' σ⁻¹ (u.B.c j).J ((A.m.band r).scale u.p.signals.κ u.p.signals.hk)
      (A.orders l σ r) H (fun t z => boardValues u.B j (x t z).1 (.inl (.inl l))) := by
  rw [joined,read_paired,World.sees_sup] at hx
  have h := (World.sees_left.mp hx.1).2
  change Emits L W' _ _ _ _ _
    (fun t z => u.B.Φ j (graphBasis (.inl l)) (x t z).1)
  rw [u.aligned j,u.mixes j l]
  exact u.p.emitted_any L hH u.scale (basal_taps (boardValues_typed u.B u.ht) u.d).pure
    W' _ h σ r l hl (u.b j l)

variable {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
  (P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃
      ((Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) +
       (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))) Z)
  (e₀ e₁ : Fin (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) ≃
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))

theorem active_letter (a : slots₀) (i : Fin (rk+rk)) (hi : 0 < meshOrder A.m q₀ e₀ a i) :
    ∃ (j : Fin rk) (l : Whole m k), i = j.castAdd rk ∧ e₀ j = .inl (.inl l) ∧
      meshOrder A.m q₀ e₀ a i = A.orders l a.1 a.2 := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=rk) (n:=rk)).surjective i
  simp only [meshOrder,D5.transport,Function.comp_apply,Equiv.symm_apply_apply] at hi ⊢
  rcases j with j|j
  · simp only [Sum.elim_inl,Function.comp_apply] at hi ⊢
    cases he : e₀ j with
    | inl y =>
      cases y with
      | inl l => exact ⟨j,l,rfl,he,by simp [outerOrder,graphOrder]⟩
      | inr l => simp [outerOrder,graphOrder,he] at hi
    | inr y => simp [outerOrder,he] at hi
  simp at hi

set_option maxHeartbeats 1800000 in
theorem marked_emits {e : Fin rk ≃ Γ} {hot : Bool} {M₀ : Matrix (Γ) (Γ) (𝓞 E)}
    (hp : Aligned P₀ e e₀ e₁ hot M₀ u.d u.B.c (boardValues u.B) u.z)
    {H : ℝ} (hH : H ≤ u.p.T) (L : ScaledModel v κ) (j : Z) (a : slots₀)
    (W' : World L.series) (x : W'.Val (fun _ => u.p.signals.S × u.Y₂))
    (hx : W'.Sees (u.joined.read L) x) (i : Fin (rk+rk)) (hi : 0 < meshOrder A.m q₀ e₀ a i) :
    Emits L W' a.1⁻¹ (u.B.c j).J ((A.m.band a.2).scale u.p.signals.κ u.p.signals.hk)
      (meshOrder A.m q₀ e₀ a i) H (fun t z => P₀.Φ j (basis i) (x t z)) := by
  obtain ⟨r,l,rfl,he,ho⟩ := active_letter (A:=A) e₀ a i hi
  rw [ho] at hi ⊢
  simp only [hp.basis_main,he]
  exact u.joined_emits hH L W' x hx j l a.1 a.2 hi

end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.joined_emits
#print axioms Erdos137.Price.StageRun.marked_emits
