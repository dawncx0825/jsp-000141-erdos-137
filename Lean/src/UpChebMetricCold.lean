import UpChebMetricExtend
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

include A in
theorem packet_nonneg (j : Whole m k) :
    0 ≤ (packet hζ 1 t (V j)).B / Erdos364.Stability.degree E := by
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  change 0 ≤ galLog 1 t (V j)
  refine sum_nonneg fun σ _ => ?_
  rw [A.m.first_eq (V j σ) (A.entry j σ)]
  refine sum_nonneg fun x _ => mul_nonneg ?_ (A.m.band x).len_pos.le
  rw [← A.orders_spec j σ x (u:=x) ⟨le_rfl,A.m.lt _ x.property⟩]
  positivity

def mixedEstimate (β : ℝ) :=
  mainBill (padHeight (hotHeight (N:=N) (fl v) o top R))
    (doubledGain S₀ δ β true fm km)
    (doubledJet A.m q₀ cutoff true fm km)

def pureEstimate (β : ℝ) :=
  mainBill (padHeight (pureHeight (N:=N) o top R))
    (doubledGain S₀ δ β false fp kp)
    (doubledJet A.m q₀ cutoff false fp kp)

set_option maxHeartbeats 2600000 in
theorem cold_reflected {c ε : ℝ}
    (hx : 1 ≤ (X:ℝ)) (ho : Function.Injective o)
    (hb : ∀ j, 0 ≤ b j) (hp : Pace o top R c) (hw : ((2*N:ℕ):ℝ)/2*(fl v).w ≤ c)
    (hδ : 0 < δ)
    (hl : ∀ σ x k, LinearIndependent E (fun i : Live ((q₀) σ x) (k+1) =>
      graphField rows d H hi i.val))
    (hd : pureBeta A.m cutoff o (graphField rows d H hi) q₀ =
      budgetB (Module.finrank ℚ E) (2*N) (Trace.profile X) (fun i => packet hζ 1 t (U i)))
    (hm : |(𝔼 j, mixedEstimate (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) (top:=top)
        (R:=R) hr v rows d H hi b δ (B j)) -
      (𝔼 j, (u j).mixedCharge rows₀ (fl v) (base j))| ≤ ε)
    (hpr : |(𝔼 j, pureEstimate (o:=o) (A:=A) (top:=top) (R:=R) rows d H hi b δ (B j)) -
      (𝔼 j, (u j).pureCharge (a:=a) (q:=q) (i:=i) hr rows₀ (base j))| ≤ ε) :
    (𝔼 j, cold (a:=a) (q:=q) (i:=i) hr rows₀ (u j) v) ≤
      D5.localBill b rows d H hi o (fl v) + (2*ε + massError E δ R rank₀) := by
  refine reflected_bound _ (fun j => (u j).mixedCharge rows₀ (fl v) (base j))
    (fun j => (u j).pureCharge (a:=a) (q:=q) (i:=i) hr rows₀ (base j))
    (panelMass (t:=t) N X U top) _ (hotHeight (N:=N) (fl v) o top R)
    (pureHeight (N:=N) o top R) (fun j => hotGain (fl v) b rows d H hi o (B j))
    (fun j => pureGain b rows d H hi o (B j)) sel
    (padHeight (hotHeight (N:=N) (fl v) o top R)) (padHeight (pureHeight (N:=N) o top R))
    (fun j => doubledGain S₀ δ (B j) true fm km)
    (fun j => doubledGain S₀ δ (B j) false fp kp)
    (fun _ => doubledJet A.m q₀ cutoff true fm km)
    (fun _ => doubledJet A.m q₀ cutoff false fp kp)
    _ _ ?_ ?_ ?_ ?_ hm hpr
  · exact fun j => (u j).cold_eq (a:=a) (q:=q) (i:=i) (v:=v) hr rows₀ (base j)
  · intro j
    apply main_difference (t:=t) (fl v) b rows d H hi o ho hζ U top R (B j) hx
    exact serial_deductions rows₀ o A.m q₀ cutoff hl _ hd
  · intro j
    refine doubled_upper A.m q₀ cutoff S₀ δ (B j) fm km ?_ ?_ hδ _ ?_
    · convert hot_det (fl v) rows₀ using 1 <;> congr! 5
    · exact fun σ i => sizes_le b hb σ i
    exact ordered_hot o ho hp hw
  exact fun j => doubled_lower rows₀ o A.m q₀ cutoff S₀ δ (B j) _
end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.cold_reflected
