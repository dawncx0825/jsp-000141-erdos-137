import UpFinalBridgeRun
namespace Erdos137.FinalPlanSheet
open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Calibration Erdos137.Calibration.Edge
open Erdos137.FinalPlan Erdos137.FinalStage Erdos137.FinalClose
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical BigOperators Topology
open Erdos137.Calibration.Edge.Joint
open Erdos137.FinalSheetAssembly Erdos137.FinalPlanSetup Erdos137.FinalOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    [Field E] [NumberField E] [Algebra F E] [Algebra K E]
    [IsGalois ℚ E]
    {r : 𝓞 F} (hr : r ^ 2 = 3) (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    {X Z N M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j, LeafData hζ t X Z (V j) (fee j)}
    {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
    (L : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (P₀ : Joint.Common E) (s₀ : GraphScale (Whole m k) (Whole m k))
    {T : Finset (FinPlace E)} (bill : FinPlace E → ℝ)
    {C ξ ε' err w R : ℝ} {l G g z : ℕ}
    [DecidableEq (Whole m k)] [NeZero (rkCard (Whole m k) (2*N))]
    {e : Fin (rkCard (Whole m k) (2*N)) ≃
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))}
    {hz : Z+1=2^z} {T_kit : Finset (FinPlace E)} {C₀ D_min tol : ℝ}
    {p : Option (Fin (Fintype.card (Whole m k) + 1)) → Nat.Primes}
    (S : JointSetup A e z hz T T_kit C₀ R D_min tol 0 l 1 G g (G^2) p)
local notation "rk" => rkCard (Whole m k) (2*N)
local notation "r₂" => r₂Card (Whole m k) (2*N)
local notation "r₄" => r₄Card (Whole m k) (2*N)
local notation "Rws" => OtherWords (m := fun _ : Fin G => r₄)


variable (P : GridPassEnv S.B) (W : WindowPrice.System E) (Q : JointSelection S P W)
    (b : Numeric A G)
    (hm : M.Prime) (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Erdos137.Up.good K M)

attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
local notation "U₀" => actualSignals S P W Q b hm hg hu

local notation "B₀" => actualSheet S P W Q b hm hg hu
local notation "J₀" => Rws Q.p_sel S.u₀ × Whole m k

local notation "Z₀" => Fin (batch G) × Rws Q.p_sel S.u₀
local notation "Γ₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)
attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles

variable [IsTotallyComplex E] {Y : Type} [Finite Y] [Nonempty Y] {A₁ : Env Y} (U₁ : Test E A₁) (hU : U₁.Pure)
  (f : Y → (Fin (batch G) × OtherWords (m:=fun _ : Fin G => r₄Card (Whole m k) (2*N)) Q.p_sel S.u₀) ×
    (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)) → 𝓞 E) (hf : A₁.Typed S.J f)
  {top : Option (Whole m k) → ℝ} (pace : Pace o top R 1) (i₀ : Fin (G^2+1))

local notation "u" => actualRun S P W Q b hm hg hu U₁ hU f hf pace
local notation "B" => ((u) 0).p.signals

theorem full_dvd (j : ℕ) : S.k_full j ∣ S.k_full (j + 1) :=
  (dvd_mul_right _ _).trans
    (prefixPower_shift_dvd (T₀:=T) (T:=T) (r:=l) (l:=l) (a:=1) rfl (by simp) 0 j)

def actualReserve
    (hfee : (B).κ * Q.res_base.fee ≤ ξ/2 * (B).scale)
    (hξ : 2 * ((1:ℕ):ℝ) * ((∑ v ∈ T, v.place.weight) * (G:ℝ)) /
      ((G ^ 2 + 1 : ℕ) : ℝ) + ξ/2 ≤ ξ) :
    ReserveSteps W (G^2) T (B).κ (B).scale ξ S.k_full := by
  letI := Q.inst_r₄
  refine mkReserveSteps (N:=N) T (B) Q.res_base Q.res_base_pure (fun _ : Z₀ => Cut.full S.J)
    Q.res_z (fun j => (Q.res_z_typed j).mono (Cut.full S.J).le) (rowDepth S P W Q) S.top
    1 (by omega) (full_dvd S) Q.res_p Q.res_d Q.res_base_tr G (ξ/2) ξ Q.hres_p_jump
    (actual_mass S P W Q b hm hg hu) ?_ ?_ hfee hξ
  · change _ = (U₀).scale * _
    rw [actual_scale]
    exact Q.hres_d_avg
  · intro j hj
    change |residualCost _ _ _ _ _ _ _ _ (U₀).scale _| ≤ _
    rw [actual_scale]
    exact Q.hres_residual j hj

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.actualReserve
