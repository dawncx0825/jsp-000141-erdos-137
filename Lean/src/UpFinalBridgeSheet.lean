import UpFinalBridgeSignals
import UpFinalSheetPartOld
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

def actualBlueprint : Catalog.Blueprint U₀ where
  e := etaCirc G
  H := fun _ => heightCirc G
  f := S.f_sec
  J := S.J
  hf := fun _ _ _ _ => rfl
  hj := rfl
  full := rfl
  low := fun _ => S.htop_Hf
  small := S.hη_lt
  levels := by
    intro y d hpow
    have hd := portion_depth_le_partsDepthBound y hpow
    refine ⟨S.hpad_z.trans (pow_le_pow_of_le_one (sub_nonneg.mpr S.hη_lt.le)
      (sub_le_self _ (etaCirc_pos G).le) hd), ?_⟩
    have hh := S.htop_em
    rw [S.hB_top] at hh
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hd)
      (by positivity : (0:ℝ) ≤ (G:ℝ)^250)).trans hh
  ι := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  factory :=
    { b := S.F_impl.b
      D := fun _ => S.F_impl.D PUnit.unit
      ℓ := S.F_impl.ℓ
      pos := fun _ => S.F_impl.pos PUnit.unit
      slack := S.F_impl.slack }

local notation "fc" => fillerCount A S.B.a_yg
local notation "r₀" => Erdos137.Calibration.Edge.candidate G (G^2) fc (Q.p_sel,Q.i_sel)
local notation "x₀" => fun j : {j // r₀ < j} => P.x_pos j.1

def actualSheet : Sheet A G :=
  Catalog.gridSheet S.B (p_sel:=Q.p_sel) (a_base:=Q.x_st.history) Q.hx.used Q.i_sel S.u₀ x₀ U₀
    (actualBlueprint S P W Q b hm hg hu) (fun w => w)

structure CardBounds (A : Arrangement hζ V U fee D) (G : ℕ) : Prop where
  gal : ((G + 1 : ℕ) : ℝ) * (Fintype.card (Gal(E/ℚ)) : ℝ) * (G : ℝ) ≤ (G : ℝ) ^ 80
  count : ∀ f ≤ G, 4 * (((G+1) * (Fintype.card (Gal(E/ℚ)) * Fintype.card A.m.s + f) : ℕ) : ℝ)
    ≤ (G:ℝ)^80

theorem card_limit (A : Arrangement hζ V U fee D) : ∀ᶠ G : ℕ in atTop, CardBounds A G := by
  let d := Fintype.card Gal(E/ℚ)
  let m₀ := Fintype.card A.m.s
  filter_upwards [eventually_ge_atTop (4:ℕ),eventually_ge_atTop d,
    eventually_ge_atTop (d*m₀)] with G h₁ h₂ h₃
  have hG : (4:ℝ) ≤ G := by exact_mod_cast h₁
  have hG' : (1:ℝ) ≤ G := by linarith
  have hd : (d:ℝ) ≤ G := Nat.cast_le.mpr h₂
  have hdm : (d:ℝ) * (m₀:ℝ) ≤ G := by exact_mod_cast h₃
  have h₂' : (G:ℝ)+1 ≤ (G:ℝ)^2 := by nlinarith only [hG]
  have h₃' : 2*(G:ℝ) ≤ (G:ℝ)^2 := by nlinarith only [hG]
  have h₅ : (G:ℝ)^5 ≤ (G:ℝ)^80 := pow_le_pow_right₀ hG' (by decide)
  constructor
  · push_cast
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul h₂' hd (by positivity) (by positivity))
      (Nat.cast_nonneg (α:=ℝ) G)
    exact h'.trans ((by ring : (G:ℝ)^2 * G * G = (G:ℝ)^4).le.trans
      (pow_le_pow_right₀ hG' (by decide)))
  · intro f hf
    push_cast
    have h' : (d:ℝ)*(m₀:ℝ)+f ≤ (G:ℝ)^2 :=
      (add_le_add hdm (Nat.cast_le.mpr hf)).trans ((two_mul _).symm.le.trans h₃')
    exact (mul_le_mul hG (mul_le_mul h₂' h' (by positivity) (by positivity))
      (by positivity) (by positivity)).trans
      ((by ring : (G:ℝ)*((G:ℝ)^2*(G:ℝ)^2) = (G:ℝ)^5).le.trans h₅)

def actualPlacement (hc : CardBounds A G) :
    (actualSheet S P W Q b hm hg hu).Placement
      (Past.old A.m r₀ x₀ (gridSlotWidth S.B) (gridSlotWidth_pos S.B)) (fun j => j.2.2)
      (-P.x_pos r₀) :=
  Catalog.gridPlacement S.B (p_sel:=Q.p_sel) (a_base:=Q.x_st.history) Q.hx.used Q.i_sel S.u₀ x₀ U₀
    (actualBlueprint S P W Q b hm hg hu) (fun w => w) rfl (fun _ _ => rfl)
    hc.gal (hc.count _ S.hf₁_le)

end
end Erdos137.FinalPlanSheet
#print axioms Erdos137.FinalPlanSheet.actualBlueprint
#print axioms Erdos137.FinalPlanSheet.actualSheet
#print axioms Erdos137.FinalPlanSheet.actualPlacement
#print axioms Erdos137.FinalPlanSheet.card_limit
