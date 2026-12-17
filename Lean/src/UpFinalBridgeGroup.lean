import UpFinalBridgeSheet
import UpFinalDirect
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
open Erdos137.FinalSheetAssembly Erdos137.FinalPlanSetup Erdos137.FinalOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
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
    {A : Arrangement hζ V U fee D} (o : Option (Whole m k) → ℕ)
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

def actualWord (j : J₀) :=
  liveWord S.B.e_rk Q.p_sel S.u₀ j.1 j.2

def actualGroup : Shadow.Group (B₀).B (B₀).e (B₀).H (B₀).f (B₀).J :=
  sliceFleet (fun j : J₀ => S.tape P (Q.x_st.basal Q.p_sel Q.i_sel).history
      (actualWord S P W Q j)) (fun _ => S.F_impl) S.hs₀

local notation "F₀" => actualGroup S P W Q b hm hg hu
local notation "a₀'" => S.a₀ ∘ actualWord S P W Q
local notation "b₀'" => S.b₀ ∘ actualWord S P W Q

theorem actual_dvd (i₀ : Fin (G^2+1)) (j : J₀) (u : Fin (batch G)) :
    S.k_sel i₀ ∣ varUMod S.r_kit a₀' b₀' j u :=
  S.hprefix_dvd i₀.val (by omega) (actualWord S P W Q j) u

variable {Y : Type} [Finite Y] [Nonempty Y] {A₁ : Env Y} (U₁ : Test E A₁) (hU : U₁.Pure)
  (i₀ : Fin (G^2+1))

def actualAssembly : Assembly W A G (S.k_sel i₀) :=
  (B₀).direct F₀ W S.r_kit a₀' b₀' (actual_dvd S P W Q i₀) U₁ hU

local notation "fc" => fillerCount A S.B.a_yg
local notation "r₀" => Erdos137.Calibration.Edge.candidate G (G^2) fc (Q.p_sel,Q.i_sel)
local notation "x₀" => fun j : {j // r₀ < j} => P.x_pos j.1

def actualLayout (hc : CardBounds A G) :
    OldLayout hζ V U fee D A
      (Past.old A.m r₀ x₀ (gridSlotWidth S.B) (gridSlotWidth_pos S.B)) (fun j => j.2.2)
      (-P.x_pos r₀) (actualAssembly S P W Q b hm hg hu U₁ hU i₀) :=
  (B₀).directLayout F₀ W S.r_kit a₀' b₀' (actual_dvd S P W Q i₀) U₁ hU
    (actualPlacement S P W Q b hm hg hu hc)

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.actualGroup
#print axioms Erdos137.FinalPlanSheet.actual_dvd
#print axioms Erdos137.FinalPlanSheet.actualAssembly
#print axioms Erdos137.FinalPlanSheet.actualLayout
