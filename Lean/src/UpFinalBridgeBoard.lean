import UpFinalBridgeInput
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
    [NeZero (rkCard (Whole m k) (2*N))]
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


local notation "Side₀" => Side (Whole m k) (2*N)
local notation "Ix₀" => Rws Q.p_sel S.u₀ × Side₀
local notation "ah" => (Q.x_st.basal Q.p_sel Q.i_sel).history

open Erdos137.FinalSheetHelpers

variable [IsTotallyComplex E] {top : Option (Whole m k) → ℝ} (pace : Pace o top R 1)
  (i₀ : Fin (G^2+1))

local notation "run₁" => concreteRun S P W Q b hm hg hu pace i₀


local notation "u" => concreteRun S P W Q b hm hg hu pace
local notation "U₁" => sideTest S P W Q i₀
local notation "p₁" => actualAssembly S P W Q b hm hg hu U₁ (sideTest_pure S P W Q i₀) i₀

theorem board_column (x : (run₁).p.signals.S) (j : Z₀) (c : Γ₀) :
    boardValues (run₁).B j x c =
      liveColumns (p₁) (rowWeights S P W Q) (sideValues S P W Q) j c x := by
  let f := liveColumns (p₁) (rowWeights S P W Q) (sideValues S P W Q) j
  suffices hs : ∀ inst : DecidableEq (Γ₀), letI := inst
      rowMap f (Pi.single c 1) x = f c x from hs _
  intro inst
  letI := inst
  rw [rowMap_single]

theorem board_typed (j : Z₀) :
    (run₁).p.signals.env.Typed S.J (boardValues (run₁).B j) := by
  intro x y h
  funext c
  rw [board_column,board_column]
  exact liveColumns_typed (p₁) (fun _ : Z₀ => Cut.full S.J) (fun _ => rfl)
    (rowWeights S P W Q) (sideValues S P W Q) (side_typed S P W Q) j c h

theorem board_live (x : (run₁).p.signals.S) (j : Z₀) (c : Whole m k) :
    boardValues (run₁).B j x (.inl (.inl c)) =
      ∑ w : Rws Q.p_sel S.u₀,
        (∏ r ∈ (Finset.univ : Finset (Fin G)).erase Q.p_sel, Q.x_st.mat r (j.2.val r) (w.val r)) *
          S.coordOut P ah (actualWord S P W Q (w,c)) (x.1 (w,c)) j.1 := by
  rw [board_column]
  change (∑ j' : Rws Q.p_sel S.u₀ × Fin (batch G), rowWeights S P W Q j c j' *
    S.coordOut P ah (actualWord S P W Q (j'.1,c)) (x.1 (j'.1,c)) j'.2) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [rowWeights, ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem concrete_widths : ((u) 0).p.signals.widths hζ V fee D 100 :=
  actual_widths S P W Q b hm hg hu

theorem concrete_mean : ((u) 0).p.signals.widthMean = (𝔼 w, rowWidth S Q.p_sel w) := rfl

theorem concrete_budget
    (hn : 0 ≤ (run₁).p.ε + (run₁).p.δ + ((run₁).p.F.work.join (run₁).p.Y).err)
    (hε : (run₁).p.ε + (run₁).p.δ + ((run₁).p.F.work.join (run₁).p.Y).err ≤
      (run₁).p.B.scale * ((G:ℝ)^106))
    {J' : Type} [Fintype J'] (b₀ : Module.Basis J' ℤ (𝓞 E))
    {D₀ : ℝ} (hD : 0 ≤ D₀)
    (hw : ∀ j x l, Within b₀ (D₀ * (G:ℝ)^100) (boardValues (run₁).B j x l))
    (hz' : ∀ j x l, Within b₀ (D₀ * (G:ℝ)^100) (Q.res_z j x l))
    (hC : 1 + 6 * (rk:ℝ) * Fintype.card J' * (log 3 + D₀) ≤ C * (G:ℝ)^4) :
    Nonempty ((run₁).Budget C) := by
  have hG : (1:ℝ) ≤ G := by have := S.hG4; exact_mod_cast (by omega : 1 ≤ G)
  exact ⟨runBudget (run₁) hG rfl rfl rfl hn hε
    (fun j => (le_add_of_nonneg_right S.hH_req_nn).trans (depth_bound S P W Q j))
    (depth_bound S P W Q) (board_typed S P W Q b hm hg hu pace i₀) Q.res_z_typed
    b₀ hD hw hz' hC⟩

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.board_live
#print axioms Erdos137.FinalPlanSheet.concrete_budget
