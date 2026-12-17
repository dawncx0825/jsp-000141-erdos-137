import UpFinalBridgePhi
import UpFinalBridgeMatrices
import UpFinalDirectJoin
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

attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
open Erdos137.FinalSheetHelpers
open Erdos137.Scalar.Sink Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
  [IsScalarTower F K E] [IsGalois ℚ K] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
  {r : 𝓞 F} {hr : r ^ 2 = 3} {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  {X Y N M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
  {A : Arrangement hζ V U fee D} {o : Option (Whole m k) → ℕ}
  {rows : Whole m k → Coordinates (2 * N) (Whole m k) → E}
  {d : Whole m k → ℕ}
  {H : Coordinates (2 * N) (Whole m k) → Coordinates (2 * N) (Whole m k) → 𝓞 E}
  {hi : ∀ j c, IsIntegral ℤ ((d j : E) * rows j c)}
  {T : Finset (FinPlace E)}

local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2 * N) (Whole m k)
local notation "rk" => Fintype.card (Γ)

local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "Mhot" => fun v => Matrix.of (hotRows ((fl) v) (graphRows rows d H hi))
local notation "Mpure" => pureMatrix (graphRows rows d H hi)
local notation "km" => arrange (hotKey o I₀ (2 * N))
local notation "kp" => arrange (pureKey I₀ (2 * N) o)
variable {w ξ ε' err : ℝ} (P₀ : Joint.Common E)
    (ps : PaceSetup o T (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)))
      (2 * N)
      (discountDepth (2 * N) (Module.finrank ℚ E) (Trace.profile X)
        (fun j => packet hζ 1 t (U j))) w)
    {l G g z : ℕ} [NeZero (rkCard (Whole m k) (2*N))]
    {e : Fin (rkCard (Whole m k) (2*N)) ≃
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))}
    {hz : Y+1=2^z} {T_kit : Finset (FinPlace E)} {C₀ D_min tol : ℝ}
    {p : Option (Fin (Fintype.card (Whole m k) + 1)) → Nat.Primes}
    (S : JointSetup A e z hz T T_kit C₀ ps.R D_min tol 0 l 1 G g (G^2) p)
variable (P : GridPassEnv S.B) (Q : JointSelection S P P₀.P)
    (b : Numeric A G)
    (hm : M.Prime) (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Erdos137.Up.good K M)

local notation "us" => concreteRun S P P₀.P Q b hm hg hu ps.pace_1
local notation "Bs" => ((us) 0).p.signals
local notation "fc" => fillerCount A S.B.a_yg
local notation "r₀" => Erdos137.Calibration.Edge.candidate G (G^2) fc (Q.p_sel,Q.i_sel)
local notation "x₀" => fun j : {j // r₀ < j} => P.x_pos j.1
local notation "d₀" => Past.old A.m r₀ x₀ (gridSlotWidth S.B) (gridSlotWidth_pos S.B)
local notation "F₁" => currentSplit S P P₀.P Q

set_option maxHeartbeats 12000000 in
theorem at_time_closed
    (facts : StageOuterFacts hr a q i hζ V U fee D A o rows d H hi T)
    (cc : Control A T l rk G D_min ps.R ξ ε' err tol)
    (hc : CardBounds A G) (size : BudgetSize E (Whole m k) (2*N) G)
    (hmx : ∀ v ∈ T, MatrixBound G ((Mhot) v)) (hpx : MatrixBound G Mpure)
    (hres : (Bs).κ * Q.res_base.fee ≤ ξ/2 * (Bs).scale)
    (hfee : ∀ j, (Bs).κ * ((us) j).c.aux.fee ≤ err/4 * (Bs).scale)
    (hd : (∑ j : Past.Index A.m r₀ X Y, ((d₀) j).len) +
      Fintype.card (Past.Index A.m r₀ X Y) * (log t + 3) ≤ (G:ℝ)^80) :
    let b₀ := fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E
    let sched := scheduled (topRoot (E := E) hr) a (i ∘ belowPlace (algebraMap K E)) (2 * N) o
    let s₀ := sched.scale (fun w' => rawGraph w' b₀ rows d H) d 1
    let bill := fun v => D5.localBill b₀ rows d H hi o ((fl) v)
    StageRun.atTime (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr (graphRows rows d H hi)
      P₀ s₀ T bill 1 1 ξ ε' err w l G 100 ps.R d₀ (fun j => j.2.2) (-P.x_pos r₀) := by
  obtain ⟨res,dvd,gap⟩ := concrete_stage S P P₀.P Q b hm hg hu ps.pace_1 cc hres
  letI : ∀ j, Fintype ((us) j).Y₂ := fun _ => Q.fin_res
  letI := Q.inst_b
  letI := Q.inst_r₂
  letI := Q.inst_r₄
  have hmatch := main_join S P P₀.P Q b hm hg hu ps.pace_1
  have hunit_m (v : FinPlace E) : IsUnit (placed km e e true ((Mhot) v)) :=
    placed_unit _ _ _ _ _ (by convert hot_det ((fl) v) (graphRows rows d H hi))
  have hunit_p : IsUnit (placed kp e e false Mpure) :=
    placed_unit _ _ _ _ _ (by convert pure_det (graphRows rows d H hi))
  refine stageRun_atTime_of_split_fit_noBasal_of_read
    (d_band:=d₀) (r':=fun j => j.2.2) (θ:=-P.x_pos r₀)
    (b_s:=batch G) (p_idx:=Q.p_sel) (u₀:=S.u₀)
    (l:=l) (radius:=1) (C:=1) (y:=100)
    (A_act:=Q.A_main) (A_blank:=Q.A_blank) (ε_clean:=2*tol)
    facts P₀ ps hd Bs (concrete_widths S P P₀.P Q b hm hg hu ps.pace_1)
    (G^2) S.k_full (prefixPower_ne T 0 l) res us (fun _ => rfl)
    dvd cc.pref cc.units
    (fun j => budget_one S P P₀.P Q b hm hg hu ps.pace_1 j size)
    (concrete_input S P P₀.P Q b hm hg hu ps.pace_1)
    (fun j => concrete_layout S P P₀.P Q b hm hg hu ps.pace_1 j hc)
    gap hfee e e
    (fun v _ j => actualProgram S P P₀.P Q b hm hg hu ps.pace_1 j km true ((Mhot) v))
    (fun j => actualProgram S P P₀.P Q b hm hg hu ps.pace_1 j kp false Mpure)
    (fun v _ j => program_aligned S P P₀.P Q b hm hg hu ps.pace_1 j km true ((Mhot) v))
    (fun j => program_aligned S P P₀.P Q b hm hg hu ps.pace_1 j kp false Mpure)
    (fun j => Q.res_base + Q.res_mod (S.k_sel j))
    (reserve_read S P P₀.P Q b hm hg hu ps.pace_1)
    id (fun _ _ _ => F₁) (fun _ => F₁) Q.x_st S.D₁ S.H_sel
    (fun v _ _ => placed km e e true ((Mhot) v))
    (fun _ => placed kp e e false Mpure)
    (fun _ => mainEquiv S P P₀.P Q)
    (fun _ => (mainIso S P P₀.P Q).local)
    (main_cost S P P₀.P Q b hm hg hu ps.pace_1)
    (fun _ _ => current_scale S P P₀.P Q b hm hg hu ps.pace_1)
    (current_scale S P P₀.P Q b hm hg hu ps.pace_1)
    (fun _ _ j _ _ L => congrArg (Test.read L) (hmatch j))
    (fun j _ _ L => congrArg (Test.read L) (hmatch j))
    (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl)
    (fun v _ j => program_phi S P P₀.P Q b hm hg hu ps.pace_1 j km true ((Mhot) v))
    (fun j => program_phi S P P₀.P Q b hm hg hu ps.pace_1 j kp false Mpure)
    (Real.exp_pos (-S.D₀_res))
    (fun v hv => split_fit S P P₀.P Q cc.shift (placed km e e true ((Mhot) v))
      ⟨hunit_m v,hmx v hv km e true⟩)
    (split_fit S P P₀.P Q cc.shift (placed kp e e false Mpure) ⟨hunit_p,hpx kp e false⟩)
    (cc.cold S.D₀_res S.hD₀_req) cc.pure

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.at_time_closed
