import UpFinalPlanBounds
import UpFinalPlanBox
import UpFinalStageTime
import UpFinalStageNoBasal
import UpFinalSheetHelpers
import UpJetMarkPlaced
import ScalarFramePriorMarkerCost

set_option autoImplicit false

namespace Erdos137.FinalSheetAssembly

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlan
open Erdos137.FinalStage Erdos137.FinalClose Erdos137.FinalSheetHelpers
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative

open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-! ## Part 1: `physicalBill` Rate Perturbation & `.read`-Congruence `NoBasal` Bridge -/

section PhysicalBillAndReadNoBasal

/-- Exact linearity of `physicalBill` with respect to the scalar width-rate parameter `B`. -/
theorem physicalBill_sub_B {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {n N : ℕ} {t : ℝ} (d : Mesh t) (q : Gal(E/ℚ) → ↥d.s → I → ℕ)
    (s : (E →+* ℂ) → I ⊕ Coordinates n J → ℝ) (δ B₁ B₂ : ℝ)
    (e₀ : Fin (Fintype.card (I ⊕ Coordinates n J)) ≃ (I ⊕ Coordinates n J))
    (M : Matrix
      (Fin (Fintype.card (I ⊕ Coordinates n J) + Fintype.card (I ⊕ Coordinates n J)))
      (Fin (Fintype.card (I ⊕ Coordinates n J) + Fintype.card (I ⊕ Coordinates n J))) (𝓞 E))
    (h : Fin (Fintype.card (I ⊕ Coordinates n J) + Fintype.card (I ⊕ Coordinates n J)) → ℝ) :
    physicalBill d q N s δ B₁ e₀ M h - physicalBill d q N s δ B₂ e₀ M h =
      (∑ i, h i) * (B₁ - B₂) := by
  unfold physicalBill mainBill Erdos137.Calibration.rowRate
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Uniform Lipschitz bound on `physicalBill` in `B` over `h ∈ orderedBox (Rk + Rk) R`. -/
theorem abs_physicalBill_sub_B_le {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {n N : ℕ} {t : ℝ} (d : Mesh t) (q : Gal(E/ℚ) → ↥d.s → I → ℕ)
    (s : (E →+* ℂ) → I ⊕ Coordinates n J → ℝ) (δ B₁ B₂ : ℝ)
    (e₀ : Fin (Fintype.card (I ⊕ Coordinates n J)) ≃ (I ⊕ Coordinates n J))
    (M : Matrix
      (Fin (Fintype.card (I ⊕ Coordinates n J) + Fintype.card (I ⊕ Coordinates n J)))
      (Fin (Fintype.card (I ⊕ Coordinates n J) + Fintype.card (I ⊕ Coordinates n J))) (𝓞 E))
    {h : Fin (Fintype.card (I ⊕ Coordinates n J) + Fintype.card (I ⊕ Coordinates n J)) → ℝ}
    {R : ℝ}
    (hh : h ∈ orderedBox
      (Fintype.card (I ⊕ Coordinates n J) + Fintype.card (I ⊕ Coordinates n J)) R) :
    |physicalBill d q N s δ B₁ e₀ M h - physicalBill d q N s δ B₂ e₀ M h| ≤
      ((Fintype.card (I ⊕ Coordinates n J) + Fintype.card (I ⊕ Coordinates n J) : ℕ) : ℝ) *
        R * |B₁ - B₂| := by
  have hbox : ∀ i, 0 ≤ h i ∧ h i ≤ R := fun i => hh.2 i
  have hsum_nn : 0 ≤ ∑ i, h i := Finset.sum_nonneg fun i _ => (hbox i).1
  have hsum_le : (∑ i, h i) ≤
      ((Fintype.card (I ⊕ Coordinates n J) + Fintype.card (I ⊕ Coordinates n J) : ℕ) : ℝ) * R := by
    calc (∑ i, h i) ≤ ∑ _i, R := Finset.sum_le_sum fun i _ => (hbox i).2
      _ = ((Fintype.card (I ⊕ Coordinates n J) + Fintype.card (I ⊕ Coordinates n J) : ℕ) : ℝ) * R := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rw [physicalBill_sub_B, abs_mul, abs_of_nonneg hsum_nn]
  exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)

section NoBasalReadHelpers

variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
  {A : Arrangement hζ V U fee D}
  {o : Option (Whole m k) → ℕ} {P : WindowPrice.System E}
  {top : Option (Whole m k) → ℝ} {R : ℝ}

local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2 * N) (Whole m k)
local notation "rk" => Fintype.card (Γ)

set_option maxHeartbeats 800000 in
/-- `.read`-congruence variant of `UpFinalStageNoBasal.split_gain_eq_cleanIncome_noBasal`,
avoiding syntactic `Test` sum-ordering equality on `F.S j`. -/
theorem split_gain_eq_cleanIncome_noBasal_of_read
    {b : ℕ} {p_idx : Fin G} {u₀ : Fin ((rk + rk) + (rk + rk))}
    (u : StageRun P A o (Fin b × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀) G N s top R)
    [Fintype u.Y₂]
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (P₀ : RowProgram E (u.p.signals.env.prod u.A₂) A₃ (rk + rk)
      (Fin b × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀))
    {e' e₀ e₁ : Fin rk ≃ Γ} {a' : Bool} {L_mat : Matrix Γ Γ (𝓞 E)}
    (p_align : Aligned P₀ e' e₀ e₁ a' L_mat u.d u.B.c (boardValues u.B) u.z)
    (R₂ : Test E u.A₂)
    (hR₂ : ∀ (v : FinPlace E) (κ : ℝ) (L : ScaledModel v κ),
      (R₂ + basal u.hz u.d).read L = u.reserve.read L)
    (hM : IsUnit P₀.M)
    {Λ Y_act Y_blank : Type} [Fintype Y_act] [Nonempty Y_act]
    [Fintype Y_blank] [Nonempty Y_blank]
    {A_act : Env Y_act} {A_blank : Env Y_blank}
    (F : Split E Λ (A_act.prod u.A₂) A_blank b p_idx u₀)
    {σ : Type} (x : State E σ G ((rk + rk) + (rk + rk))) (D₁ H : ℝ)
    (L₀ : Factor E (rk + rk)) (h : Fin (rk + rk) → ℝ) (hh : ∀ l_k, 0 ≤ h l_k) (j : Λ)
    (π₁ : Y_act → u.p.signals.S) (hf₁ : A_act.Local u.p.signals.env π₁)
    (hcost : ∀ T : Test E (u.p.signals.env.prod u.A₂),
      P.C.cost (T.pull (local_prod_fst (A₂ := u.A₂) hf₁)) = P.C.cost T)
    (hs_scale : F.scale = u.p.signals.scale)
    (hs_S_read : ∀ {v₀ : FinPlace E} {κ₀ : ℝ} (L_m : ScaledModel v₀ κ₀),
      (F.S j).read L_m =
        ((joinedNoBasal u R₂).pull (local_prod_fst (A₂ := u.A₂) hf₁)).read L_m)
    (hs_c : ∀ i, F.c i.1 = P₀.c i)
    (hs_d : ∀ i, laneBase (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀ D₁ x.step i.2 = P₀.d i)
    (hs_M : P₀.M = L₀)
    (hs_Phi : ∀ i v y, (F.f i.1 (halfCoeffs p_idx u₀ x.mat i.2 v)) y = P₀.Φ i v (π₁ y.1, y.2)) :
    F.gain P x D₁ H L₀ h j = cleanIncome u P₀ h := by
  let _ := u.neY₂
  let hloc := local_prod_fst (A₂ := u.A₂) hf₁
  let S_pull := (joinedNoBasal u R₂).pull hloc
  have hx_eq :
      (F.program x D₁ L₀ 0 (evenDepth (rk + rk) H)).xTest S_pull h =
        (P₀.xTest (joinedNoBasal u R₂) h).pull hloc := by
    unfold RowProgram.xTest rowTest
    rw [map_add, map_sum]
    refine congrArg (S_pull + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Test.tap, Test.pull_run]
    refine congrArg₂ Test.tap (Tap.ext (hs_c i) (funext fun y => ?_) rfl) ?_
    · change (F.f i.1 (halfCoeffs p_idx u₀ x.mat i.2 (L₀ l))) y = P₀.Φ i (P₀.M l) (π₁ y.1, y.2)
      rw [hs_M, hs_Phi]
    · exact congrArg (· + h l) (hs_d i)
  have hlb_eq :
      (F.program x D₁ 0 0 0).leftBase S_pull =
        (P₀.leftBase (joinedNoBasal u R₂)).pull hloc := by
    unfold RowProgram.leftBase rowTest
    rw [map_add, map_sum]
    refine congrArg (S_pull + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Test.tap, Test.pull_run]
    refine congrArg₂ Test.tap (Tap.ext (hs_c i) (funext fun y => ?_) rfl) ?_
    · exact hs_Phi i (basis (n := rk + rk) l) y
    · exact hs_d i
  have hcost_x :
      P.C.cost ((F.program x D₁ L₀ 0 (evenDepth (rk + rk) H)).xTest (F.S j) h) =
        P.C.cost ((P₀.xTest (joinedNoBasal u R₂) h).pull hloc) := by
    rw [← hx_eq]
    refine P.C_transfer.cost_congr fun L_m => ?_
    unfold RowProgram.xTest
    rw [Test.read_add, Test.read_add, hs_S_read L_m]
  have hcost_lb :
      P.C.cost ((F.program x D₁ 0 0 0).leftBase (F.S j)) =
        P.C.cost ((P₀.leftBase (joinedNoBasal u R₂)).pull hloc) := by
    rw [← hlb_eq]
    refine P.C_transfer.cost_congr fun L_m => ?_
    unfold RowProgram.leftBase
    rw [Test.read_add, Test.read_add, hs_S_read L_m]
  have hcx : P.C.cost (P₀.xTest (joinedNoBasal u R₂) h) = P.C.cost (P₀.xTest (joinedClean u) h) :=
    P.C_transfer.cost_congr fun L_m => xTest_noBasal_read_eq u p_align R₂ hR₂ h hM hh L_m
  have hcl : P.C.cost (P₀.leftBase (joinedNoBasal u R₂)) = P.C.cost (joinedClean u) :=
    P.C_transfer.cost_congr fun L_m => leftBase_noBasal_read_eq u p_align R₂ hR₂ L_m
  dsimp only [Split.gain, Split.take, Split.leftPay]
  rw [hcost_x, hcost_lb, hcost, hcost, hcx, hcl, hs_scale, cleanIncome, sub_div]

end NoBasalReadHelpers

section NoBasalAtTimeRead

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

set_option maxHeartbeats 800000 in
/-- `.read`-congruence variant of `UpFinalStageNoBasal.stageRun_atTime_of_split_fit_noBasal`. -/
theorem stageRun_atTime_of_split_fit_noBasal_of_read
    (facts : StageOuterFacts hr a q i hζ V U fee D A o rows d H hi T)
    (P₀ : Joint.Common E)
    {w radius C ξ ε' err : ℝ}
    (ps : PaceSetup o T (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)))
      (2 * N)
      (discountDepth (2 * N) (Module.finrank ℚ E) (Trace.profile X)
        (fun j => packet hζ 1 t (U j))) w)
    {l G y : ℕ} {δ : Type} [Fintype δ] {d_band : δ → Band} {r' : δ → Parts X Y} {θ : ℝ}
    (hd_band : (∑ j, (d_band j).len) + Fintype.card δ * (Real.log t + 3) ≤ (G : ℝ) ^ 80)
    (S : Signals (Whole m k) E X Y G) (hS_wid : S.widths hζ V fee D y)
    {b_s : ℕ} {p_idx : Fin G} {u₀ : Fin ((rk + rk) + (rk + rk))}
    (τ : ℕ) (b : ℕ → ℕ) (hb_ne : ∀ n, NeZero (b n))
    (res : ReserveSteps P₀.P τ T S.κ S.scale ξ b)
    (u : ∀ j : Fin (τ + 1),
      StageRun P₀.P A o (Fin b_s × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀)
        G N (b j) ps.top ps.R)
    [∀ j, Fintype (u j).Y₂]
    (hu_sig : ∀ j, (u j).p.signals = S)
    (h_dvd : ∀ j : Fin (τ + 1), b j * (Carry.support T) ^ l ∣ b (j.val + res.a))
    (h_log : ∀ j : Fin (τ + 1), Real.log (b j) ≤ radius * (G : ℝ) ^ 40)
    (h_units : ∀ j : Fin (τ + 1), ∀ v : FinPlace E, v ∉ T → v.abv (b j) = 1)
    (h_budget : ∀ j, Nonempty ((u j).Budget C))
    (h_input : ∀ j, Nonempty (u j).Input)
    (h_old : ∀ j, Nonempty (OldLayout hζ V U fee D A d_band r' θ (u j).p))
    (h_gap : ∀ j, ∀ v ∈ T, res.gap j v = (u j).gap (b (j.val + res.a)) v)
    (h_fee : ∀ j, S.κ * (u j).c.aux.fee ≤ err / 4 * S.scale)
    {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (e₀ e₁ : Fin rk ≃ Γ)
    (Pm : ∀ v ∈ T, ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk + rk)
      (Fin b_s × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀))
    (Pp : ∀ j, RowProgram E ((u j).p.signals.env.prod (u j).A₂) A₃ (rk + rk)
      (Fin b_s × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀))
    (am : ∀ v (hv : v ∈ T) j,
      Aligned (Pm v hv j) (arrange (hotKey o I₀ (2 * N))) e₀ e₁ true
        (Matrix.of (hotRows (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
          (graphRows rows d H hi)))
        (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    (ap : ∀ j,
      Aligned (Pp j) (arrange (pureKey I₀ (2 * N) o)) e₀ e₁ false
        (pureMatrix (graphRows rows d H hi))
        (u j).d (u j).B.c (boardValues (u j).B) (u j).z)
    (R₂ : ∀ j : Fin (τ + 1), Test E (u j).A₂)
    (hR₂ : ∀ j (v : FinPlace E) (κ : ℝ) (L : ScaledModel v κ),
      (R₂ j + basal (u j).hz (u j).d).read L = (u j).reserve.read L)
    {Λ_s Y_act Y_blank σ_s : Type} [Fintype Y_act] [Nonempty Y_act]
    [Fintype Y_blank] [Nonempty Y_blank]
    {A_act : Env Y_act} {A_blank : Env Y_blank}
    (j_map : Fin (τ + 1) → Λ_s)
    (F_m : ∀ v ∈ T, ∀ j : Fin (τ + 1), Split E Λ_s (A_act.prod (u j).A₂) A_blank b_s p_idx u₀)
    (F_p : ∀ j : Fin (τ + 1), Split E Λ_s (A_act.prod (u j).A₂) A_blank b_s p_idx u₀)
    (x_st : State E σ_s G ((rk + rk) + (rk + rk)))
    (D₁_s H_s : ℝ)
    (L_m : ∀ v ∈ T, Fin (τ + 1) → Factor E (rk + rk))
    (L_p : Fin (τ + 1) → Factor E (rk + rk))
    (π₁ : ∀ j : Fin (τ + 1), Y_act → (u j).p.signals.S)
    (hf₁ : ∀ j : Fin (τ + 1), A_act.Local (u j).p.signals.env (π₁ j))
    (hcost : ∀ j (T₀ : Test E ((u j).p.signals.env.prod (u j).A₂)),
      P₀.P.C.cost (T₀.pull (local_prod_fst (A₂ := (u j).A₂) (hf₁ j))) = P₀.P.C.cost T₀)
    (hsm_scale : ∀ v (hv : v ∈ T) j, (F_m v hv j).scale = (u j).p.signals.scale)
    (hsp_scale : ∀ j, (F_p j).scale = (u j).p.signals.scale)
    (hsm_S : ∀ v (hv : v ∈ T) j {v₀ : FinPlace E} {κ₀ : ℝ} (L₀ : ScaledModel v₀ κ₀),
      ((F_m v hv j).S (j_map j)).read L₀ =
        ((joinedNoBasal (u j) (R₂ j)).pull (local_prod_fst (A₂ := (u j).A₂) (hf₁ j))).read L₀)
    (hsp_S : ∀ j {v₀ : FinPlace E} {κ₀ : ℝ} (L₀ : ScaledModel v₀ κ₀),
      ((F_p j).S (j_map j)).read L₀ =
        ((joinedNoBasal (u j) (R₂ j)).pull (local_prod_fst (A₂ := (u j).A₂) (hf₁ j))).read L₀)
    (hsm_c : ∀ v (hv : v ∈ T) j i', (F_m v hv j).c i'.1 = (Pm v hv j).c i')
    (hsp_c : ∀ j i', (F_p j).c i'.1 = (Pp j).c i')
    (hsm_d : ∀ v (hv : v ∈ T) j i',
      laneBase (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀ D₁_s x_st.step i'.2 =
        (Pm v hv j).d i')
    (hsp_d : ∀ j i',
      laneBase (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀ D₁_s x_st.step i'.2 =
        (Pp j).d i')
    (hsm_M : ∀ v (hv : v ∈ T) j, (Pm v hv j).M = L_m v hv j)
    (hsp_M : ∀ j, (Pp j).M = L_p j)
    (hsm_Phi : ∀ v (hv : v ∈ T) j i' v' y',
      ((F_m v hv j).f i'.1 (halfCoeffs p_idx u₀ x_st.mat i'.2 v')) y' =
        (Pm v hv j).Φ i' v' (π₁ j y'.1, y'.2))
    (hsp_Phi : ∀ j i' v' y',
      ((F_p j).f i'.1 (halfCoeffs p_idx u₀ x_st.mat i'.2 v')) y' =
        (Pp j).Φ i' v' (π₁ j y'.1, y'.2))
    {δ_mass ε_clean : ℝ} (hδ : 0 < δ_mass)
    (hsplit_m : ∀ v (hv : v ∈ T), ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l' => A.orders l' τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pm v hv j).M h) -
        (𝔼 j : Fin (τ + 1), (F_m v hv j).gain P₀.P x_st D₁_s H_s (L_m v hv j) h (j_map j))| ≤ ε_clean)
    (hsplit_p : ∀ h ∈ orderedBox (rk + rk) ps.R,
      |(𝔼 j : Fin (τ + 1),
          physicalBill A.m (fun τ' x' => graphOrder (N := Coordinates (2 * N) (Whole m k))
            (fun l' => A.orders l' τ' x'))
            (Fintype.card (Parts X Y))
            (baseSizes E (Coordinates (2 * N) (Whole m k))
              (fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E))
            δ_mass (Module.finrank ℚ E * (S.widthMean - Real.log (b j))) e₀ (Pp j).M h) -
        (𝔼 j : Fin (τ + 1), (F_p j).gain P₀.P x_st D₁_s H_s (L_p j) h (j_map j))| ≤ ε_clean)
    (hε' : 2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) +
      massError E δ_mass ps.R rk ≤ ε')
    (herr : 2 * (ε_clean + 2 * (edgeCount hζ V U fee D A * (4 * eps G * (G : ℝ) ^ 300))) ≤ err) :
    let b₀ := fun l' => (packet hζ 1 t (V l')).B / Erdos364.Stability.degree E
    let g := scheduled (topRoot (E := E) hr) a (i ∘ belowPlace (algebraMap K E)) (2 * N) o
    let s₀ := g.scale (fun w' => rawGraph w' b₀ rows d H) d 1
    let bill := fun v => D5.localBill b₀ rows d H hi o
      (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
    StageRun.atTime (a := a) (q := q) (i := i) (o := o) (A := A)
      hr (graphRows rows d H hi) P₀ s₀ T bill radius C ξ ε' err w l G y ps.R
      d_band r' θ := by
  refine stageRun_atTime_of_gain_fit facts P₀ ps hd_band S hS_wid
    (Fin b_s × OtherWords (m := fun _ : Fin G => (rk + rk) + (rk + rk)) p_idx u₀)
    τ b hb_ne res u hu_sig h_dvd h_log h_units h_budget h_input h_old h_gap h_fee e₀ e₁
    Pm Pp am ap
    (fun v hv j h => (F_m v hv j).gain P₀.P x_st D₁_s H_s (L_m v hv j) h (j_map j))
    (fun j h => (F_p j).gain P₀.P x_st D₁_s H_s (L_p j) h (j_map j))
    ?_ ?_ hδ hsplit_m hsplit_p hε' herr
  · intro v hv j h hh
    have hm_unit : IsUnit (Pm v hv j).M := by
      rw [(am v hv j).matrix]
      exact placed_unit (arrange (hotKey o I₀ (2 * N))) e₀ e₁ true
        (Matrix.of (hotRows (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
          (graphRows rows d H hi)))
        (by
          convert hot_det (mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E)) v)
            (graphRows rows d H hi))
    exact split_gain_eq_cleanIncome_noBasal_of_read (u j) (Pm v hv j) (am v hv j) (R₂ j) (hR₂ j)
      hm_unit (F_m v hv j) x_st D₁_s H_s (L_m v hv j) h
      (fun k' => (hh.2 k').1) (j_map j) (π₁ j) (hf₁ j) (hcost j)
      (hsm_scale v hv j) (hsm_S v hv j) (hsm_c v hv j) (hsm_d v hv j) (hsm_M v hv j)
      (hsm_Phi v hv j)
  · intro j h hh
    have hp_unit : IsUnit (Pp j).M := by
      rw [(ap j).matrix]
      exact placed_unit (arrange (pureKey I₀ (2 * N) o)) e₀ e₁ false
        (pureMatrix (graphRows rows d H hi))
        (by convert pure_det (graphRows rows d H hi))
    exact split_gain_eq_cleanIncome_noBasal_of_read (u j) (Pp j) (ap j) (R₂ j) (hR₂ j)
      hp_unit (F_p j) x_st D₁_s H_s (L_p j) h
      (fun k' => (hh.2 k').1) (j_map j) (π₁ j) (hf₁ j) (hcost j)
      (hsp_scale j) (hsp_S j) (hsp_c j) (hsp_d j) (hsp_M j)
      (hsp_Phi j)

end NoBasalAtTimeRead

end PhysicalBillAndReadNoBasal

end
end Erdos137.FinalSheetAssembly

#print axioms Erdos137.FinalSheetAssembly.physicalBill_sub_B
#print axioms Erdos137.FinalSheetAssembly.abs_physicalBill_sub_B_le
#print axioms Erdos137.FinalSheetAssembly.split_gain_eq_cleanIncome_noBasal_of_read
#print axioms Erdos137.FinalSheetAssembly.stageRun_atTime_of_split_fit_noBasal_of_read
