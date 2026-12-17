import UpJetRatePair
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

variable {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
  (P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃
      ((Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) +
       (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))) Z)
  (e₀ e₁ : Fin (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) ≃
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))

set_option maxHeartbeats 2000000
variable {σ : Type} {g₁ : ℕ} {w : Fin g₁ → ℕ}
    (T : Finset (Fin g₁ × σ)) (shift : Fin g₁ × σ → ℕ)
    (C : Fin g₁ × σ → Band) (B : Band)
    (hb : ∀ k ∈ T, C k ≤ B)
    (hs : (T : Set (Fin g₁ × σ)).Pairwise fun k l => Disjoint (C k : Set ℝ) (C l : Set ℝ))
    (ht : ∀ k ∈ T, (C k).lo * t ≤ (C k).hi)
    (req : ∀ k : Fin g₁ × σ, Gal(E/ℚ) × ↥A.m.s → Fin (w k.1) → ℕ)

local notation "R₀" => meshLedger A.m T Prod.fst shift C B hb hs ht req

/-- The current-position emission for a program sweep, with the order before
any padding by blank letters. The depth bound follows from the board cap. -/
theorem fiber_emits {e : Fin rk ≃ Γ} {hot : Bool} {M₀ : Matrix (Γ) (Γ) (𝓞 E)}
    (hp : Aligned P₀ e e₀ e₁ hot M₀ u.d u.B.c (boardValues u.B) u.z)
    (j : Z) {h H : ℝ} (hd : h ≤ u.d j) (hH : H ≤ R)
    (L : ScaledModel v κ) (k₀ : Fin g₁ × σ)
    (hscale : (v.resPrime.val:ℝ)^(shift k₀) * (C k₀).lo = u.p.signals.κ)
    (a : slots₀) (W' : World L.series) (x : W'.Val (fun _ => u.p.signals.S × u.Y₂))
    (hx : W'.Sees (u.joined.read L) x) (i : Fin (rk+rk)) (hi : 0 < meshOrder A.m q₀ e₀ a i) :
    Emits L W' ((R₀).τ k₀ a) (u.B.c j).J
      (Cold.physical v.resPrime ((R₀).shift k₀) ((R₀).D k₀ a))
      (meshOrder A.m q₀ e₀ a i) (h+H) (fun t z => P₀.Φ j (basis i) (x t z)) := by
  rw [meshLedger_physical A.m T Prod.fst shift C B hb hs ht req v.resPrime k₀ a
    u.p.signals.hk hscale]
  exact u.marked_emits P₀ e₀ e₁ hp ((add_le_add hd hH).trans (u.cap j)) L j a W' x hx i hi

end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.fiber_emits
