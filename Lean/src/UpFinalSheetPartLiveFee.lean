import UpFinalSheetPartPage
import UpFinalSheetPartCeiling
import UpFinalSheetPartBlank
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
open Erdos137.FinalSheetAssembly.MarkSum

local notation "fc" => fillerCount A S.B.a_yg
local notation "ix" => Erdos137.Calibration.Edge.candidate G (G^2) fc
local notation "NN" => G * (G^2 + fc)
local notation "r₀" => ix (Q.p_sel,Q.i_sel)
local notation "x₀" => fun j : {j // r₀ < j} => P.x_pos j.1
local notation "a₁" => (Q.x_st.basal Q.p_sel Q.i_sel).history
local notation "rows" => Rws Q.p_sel S.u₀
local notation "Mk" => MarkIndex (rows) (Whole m k) X Z
local notation "K₀" => Fin (Calendar.batch G)
local notation "Nm" => Nominal (U₀) hζ V U fee D A
local notation "fib" => fun j : Mk =>
  OldFiberTag S.B Q.p_sel S.u₀ j.1 j.2.1 j.2.2

def maxRows := Fintype.card (Fin G → Fin (r₄Card (Whole m k) (2*N)))
theorem maxRows_le : Fintype.card (rows) ≤ maxRows (G:=G) (m:=m) (k:=k) (N:=N) :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

def liveBudget (u : Fin NN) (x : {j // u < j} → ℝ) :=
  (maxRows (G:=G) (m:=m) (k:=k) (N:=N) : ℝ) * ((Fintype.card (Whole m k) : ℝ) *
    ((Fintype.card (Parts X Z) : ℝ) * (batch G *
      ((((G+1) * (Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s + fc) : ℕ) : ℝ) *
        S.feeCeil u x))))

private theorem old_mark_bound (j : Mk) (u : K₀) (b' : (fib) j) :
    ((B₀).track (Sum.inl ⟨j,u,b'⟩)).old.fee ≤ S.feeCeil r₀ x₀ := by
  let v := (j.1,j.2.1)
  let q := actualWord S P W Q v
  let ht := ((B₀).track (Sum.inl ⟨j,u,b'⟩)).typed
  exact S.fee_one P (a₁) q (j.2.2,u) (oldFiberAct b')
    (fun y : (U₀).S => y v) (S.hf_sec_mass j.2.2) ht r₀ x₀
    (oldFiberSlot S.B Q.hx.used Q.i_sel S.u₀ j.1 j.2.1 j.2.2 b') _

theorem liveFee :
    (archived (B₀).track (B₀).old).fee ≤ liveBudget S r₀ x₀ := by
  unfold archived
  rw [map_sum, ← Finset.sum_attach]
  erw [← Equiv.sum_comp (Catalog.decoded (Mk) K₀ (fib) (Nm)).symm, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  unfold liveBudget
  have hc := S.feeCeil_nn r₀ x₀
  refine sumCap (by positivity) (maxRows_le S P W Q) (fun r => ?_)
  rw [Fintype.sum_prod_type]
  refine sumCap (by positivity) le_rfl (fun i => ?_)
  refine sumCap (by positivity) le_rfl (fun y => ?_)
  rw [Fintype.sum_prod_type]
  refine sumCap (by positivity) (Fintype.card_fin _).le (fun u => ?_)
  refine sumCap hc (oldFiberTag_card_le S.B Q.p_sel S.u₀ r i y) (fun d => ?_)
  exact old_mark_bound S P W Q b hm hg hu (r,i,y) u d

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.liveFee
