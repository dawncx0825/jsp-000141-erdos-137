import UpChebMetricSelected
import UpChebMetricChange

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open Erdos137.Calibration
open scoped Classical BigOperators
noncomputable section

theorem fit_difference {Λ : Type} [Fintype Λ] {ε : ℝ}
    (P Q I J p q C : Λ → ℝ)
    (hp : |(𝔼 j, P j) - (𝔼 j, I j)| ≤ ε)
    (hq : |(𝔼 j, Q j) - (𝔼 j, J j)| ≤ ε)
    (he : ∀ j, P j - Q j = p j - q j) (hc : ∀ j, C j = I j - J j) :
    (𝔼 j, C j) ≤ (𝔼 j, (p j - q j)) + 2*ε := by
  simp only [hc,← he,expect_sub_distrib]
  linarith only [(abs_le.mp hp).1,(abs_le.mp hq).2]

variable {E : Type} [Field E] [NumberField E]

theorem feeAt_total {I J : Type} [Fintype I] [Fintype J] {n : ℕ}
    (w : I ⊕ Coordinates n J → ℝ) (μ : (E →+* ℂ) → I ⊕ Coordinates n J → ℝ) (c : ℝ) :
    (∑ σ, feeAt w (μ σ) c) =
      (∑ σ, ∑ i, w i * μ σ i) + (Module.finrank ℚ E:ℝ) * c * (∑ i, w i) := by
  simp only [feeAt,mul_add,sum_add_distrib,← sum_mul,sum_const,card_univ,
    nsmul_eq_mul,Embeddings.card]
  ring

variable {α : Type} [Fintype α] {m : α → ℕ} {k N : ℕ}
  (b : Whole m k → ℝ) (R : Whole m k → Coordinates (2*N) (Whole m k) → E)
  (z : Whole m k → ℕ)
  (A : Coordinates (2*N) (Whole m k) → Coordinates (2*N) (Whole m k) → 𝓞 E)
  (hi : ∀ i j, IsIntegral ℤ ((z i:E)*R i j)) (o : Option (Whole m k) → ℕ)
  [IsGalois ℚ E] [IsTotallyComplex E] {u : E} (hu : u^2=3)
  (a : ℕ) (j : FinitePlace E → Fin 12) (ho : Function.Injective o)
  {M X : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (U : Whole m k → Actual E) (top : Option (Whole m k) → ℝ) (H c : ℝ)
local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))

/- The pure formula is exact for arbitrary top.
The term commonFee is independent of top. -/
set_option maxHeartbeats 1600000 in
include ho in
theorem main_pure (p : FeeIndex (I₀) (2*N) (Whole m k) → ℝ)
    (hp : Deductions o (budgetB (Module.finrank ℚ E) (2*N) (Trace.profile X)
        (fun i => packet hζ 1 t (U i))) p) :
    mainBill (pureHeight (N:=N) o top H)
      (pureGain b R z A hi o (Module.finrank ℚ E * c)) p =
    purePrice (X:=X) (t:=t) b R z A o hu a j hζ U top H c (pureRates b R z A hi o) := by
  have h₁ : ∀ σ, Tracks (standardMatrix b R z A hi σ) (pureKey (I₀) (2*N) o)
      (pureRates b R z A hi o σ) := by
    unfold standardMatrix pureRates
    apply tracks_feeRow
    · exact fun _ _ => Real.exp_pos _
    convert pure_det (graphRows R z A hi) using 1 <;> congr! 4
  have h := standard_fee b R z A hi o hu a j ho _ h₁ (Trace.profile X)
    (fun i => packet hζ 1 t (U i)) top H c
  dsimp only at h
  have hsum := feeAt_total (paceDepth (I₀) (2*N) top H) (pureRates b R z A hi o) c
  unfold pureRates at hsum
  unfold pureHeight pureGain
  rw [main_fee,Deductions.pay o hp ho,← hsum]
  have sub (x y z v : ℝ) (he : x - y = z + v) : x - v = y + z := by linarith
  exact sub _ _ _ _ h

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

local notation "pout" => fun j => packet hζ 1 t (U j)
local notation "Δ₀" => discountDepth (2*N) (Module.finrank ℚ E) (Trace.profile X) pout
local notation "shifted" => reduced (2*N) (Module.finrank ℚ E) (Trace.profile X) pout top
local notation "read₀" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A rows₀

set_option maxHeartbeats 3200000 in
theorem change_selected {u₀ : E} (hu : u₀^2=3) (a₀ : ℕ) (j₀ : FinitePlace E → Fin 12)
    (w : Λ → ℝ) (Pp : Programs) {c ε : ℝ} (ho : Function.Injective o)
    (hp : Pace o top R c) (hc : ∀ l, |(Δ₀) l| ≤ c)
    (hl : ∀ σ x k, LinearIndependent E (fun i : Live ((q₀) σ x) (k+1) =>
      graphField rows d H hi i.val))
    (hd : pureBeta A.m cutoff o (graphField rows d H hi) q₀ =
      budgetB (Module.finrank ℚ E) (2*N) (Trace.profile X) pout)
    (ap : ∀ j, Aligned (Pp j) (arrange kp) e₀ e₁ false fp
      (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    (hfit : ProgramFit b u (fun j => Module.finrank ℚ E * w j) δ e₀ Pp ε) :
    let s₀ := (scheduled hu a₀ j₀ (2*N) o).scale (fun v => rawGraph v b rows d H) d 1
    let pred := predict (2*N) (Module.finrank ℚ E) (Trace.profile X) pout s₀
    (𝔼 j, (read₀ (u j).c).change W) ≤
      (𝔼 j, (pred (w j) shifted - pred (w j) top)) + 2*ε := by
  intro s₀ pred
  have hR : 0 ≤ R := by linarith only [hp.nn,hp.lo none,hp.hi none]
  let h (y : Option (Whole m k) → ℝ) := padHeight (pureHeight (N:=N) o y R)
  let P (y : Option (Whole m k) → ℝ) (j : Λ) :=
    physicalBill A.m q₀ cutoff S₀ δ (Module.finrank ℚ E * w j) e₀ (Pp j).M (h y)
  let I (y : Option (Whole m k) → ℝ) (j : Λ) :=
    (u j).income (Pp j) (W.C.cost (u j).seedTest) (h y)
  have he (y : Option (Whole m k) → ℝ) (j : Λ) :
      P y j = commonFee R (w j) (pureRates b rows d H hi o) + pred (w j) y := by
    unfold P h
    rw [(ap j).matrix,placed_bill,doubled_lower]
    exact main_pure (X:=X) (t:=t) b rows d H hi o hu a₀ j₀ ho hζ U y R (w j) _
      (serial_deductions rows₀ o A.m q₀ cutoff hl _ hd)
  refine fit_difference (P shifted) (P top) (I shifted) (I top)
    (fun j => pred (w j) shifted) (fun j => pred (w j) top)
    (fun j => (read₀ (u j).c).change W) ?_ ?_ ?_ ?_
  · exact hfit (h shifted) (pad_ordered _ _ hR (ordered_pure o ho (hp.adjusted hc)))
  · exact hfit (h top) (pad_ordered _ _ hR (ordered_pure o ho hp))
  · intro j
    rw [he,he,add_sub_add_left_eq_sub]
  intro j
  exact income_change (a:=a) (q:=q) (i:=i) hr rows₀ (u j) (Pp j) e₀ e₁ (ap j)
    (W.C.cost (u j).seedTest)

end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.D5.main_pure
#print axioms Erdos137.Price.StageRun.change_selected
