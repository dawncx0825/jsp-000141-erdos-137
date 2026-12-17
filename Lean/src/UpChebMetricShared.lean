import UpChebMetricRowsTest
import UpChebPriceCommon
import GeomTariffRows

namespace Erdos137.Price.D5
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus
open Erdos137.Calibration NumberField Finset
open scoped Classical
noncomputable section
variable {E X Y Z T I : Type} [Field E] [NumberField E]
  [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  [Fintype T] [DecidableEq T] [Fintype I] {n : ℕ}
  {A : Env X} {B : Env Y} {C : Env Z}
  {P : RowProgram E (A.prod B) C (n+n) I}
  {c : I → Cut} {x : I → X → T → 𝓞 E} {z : I → Y → T → 𝓞 E}
  {e e₀ e₁ : Fin n ≃ T} {a : Bool} {L : Matrix T T (𝓞 E)} {d : I → ℝ}
  (p : Aligned P e e₀ e₁ a L d c x z)
set_option linter.unusedSectionVars false

include p in
theorem Aligned.basis_value (i : I) (j : Fin (n+n)) (y : X × Y) :
    P.Φ i (basis j) y = joinLetters e₀ e₁ (x i y.1) (z i y.2) j := by
  rw [p.eval,sum_eq_single j]
  · simp [basis]
  · intro k _ hk
    rw [basis,Pi.single_eq_of_ne hk,zero_mul]
  · simp

include p in
theorem Aligned.basis_main (i : I) (j : Fin n) (y : X × Y) :
    P.Φ i (basis (j.castAdd n)) y = x i y.1 (e₀ j) := by
  rw [p.basis_value]
  simp [joinLetters]

include p in
theorem Aligned.basis_reserve (i : I) (j : Fin n) (y : X × Y) :
    P.Φ i (basis (Fin.natAdd n j)) y = z i y.2 (e₁ j) := by
  rw [p.basis_value]
  simp [joinLetters]

/- The spare map, clock and triangular matrix may be chosen later. -/
include p in
theorem Aligned.xTest_agree {Z' : Type} [Finite Z'] [Nonempty Z'] {C' : Env Z'}
    {Q : RowProgram E (A.prod B) C' (n+n) I}
    (q : Aligned Q e e₀ e₁ a L d c x z) (S : Test E (A.prod B)) (h : Fin (n+n) → ℝ) :
    P.xTest S h = Q.xTest S h := by
  simp only [RowProgram.xTest,rowTest]
  refine congrArg (S + ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  refine congrArg₂ Test.tap (Tap.ext (congrFun (p.hc.trans q.hc.symm) i)
    (funext fun y => ?_) rfl) ?_
  · change P.Φ i (P.M j) y = Q.Φ i (Q.M j) y
    erw [p.eval,q.eval,p.matrix,q.matrix]
  rw [p.hd,q.hd]

end
end Erdos137.Price.D5
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical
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



open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Prior OAI.NumberTheory.Beal.Jets
variable {G s : ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}
variable {hζ V U fee D A o}
open D5 Erdos137.Calibration

namespace StageRun

theorem joined_pure (u : StageRun W A o Z G N s top R) : u.joined.Pure := by
  refine RowProgram.paired_pure _ _ ?_ u.reserve_pure
  unfold seedTest
  apply Joint.Rows.pure_group
  unfold Signals.scheduledPlan nowPlan pool
  exact catalog_pure _ _ _ _ u.c.pure

theorem scale_schedule {γ : Type} [Fintype γ] {b : ℕ}
    (u : StageRun W A o (Fin b × γ) G N s top R) {ω : ℝ}
    (hw : ∀ j, (u.B.c j).J.mass = ω) :
    u.p.signals.scale = (b:ℝ)*ω*Fintype.card γ := by
  rw [← u.mass]
  simp only [hw,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  ring

end StageRun
namespace Sheet
variable (S : Sheet A G)
  (Y₀ : Stage E S.fleet.work.env) (h₀ : Y₀.Flat)
  {Z₁ : Type} [Finite Z₁] [Nonempty Z₁] (A₁ : Env Z₁)
set_option quotPrecheck false
local notation "S₀" => extraSignals S.B S.fleet Y₀ h₀ A₁
local notation "n₀" => Fintype.card (Γ)
variable (B : S.SharedBoard Y₀ h₀ A₁ N o top R Z)
    (seed : S.Seed W s) (U₁ : Test E A₁) (hU₁ : U₁.Pure)
local notation "u₀" => stage S Y₀ h₀ A₁ B seed U₁ hU₁

variable {Y₃ : Type} [Finite Y₃] [Nonempty Y₃] {A₃ : Env Y₃}
    (e e₀ e₁ : Fin (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) ≃
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))
    (hot : Bool) (M₀ : Matrix
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))
      (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)) (𝓞 E))
    (clock : ℕ → ℝ)
    (Q : Matrix
      (Fin ((Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) +
       (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))))
      (Fin ((Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) +
       (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))))) (𝓞 E))
    (Ψ : Z →
      (Fin ((Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))) +
       (Fintype.card (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k)))) → 𝓞 E) →ₗ[𝓞 E] (Y₃ → 𝓞 E))
    (hΨ : ∀ i v, A₃.Typed (B.B.c i).J (Ψ i v))

def sharedProgram : RowProgram E ((S₀).env.prod B.A₂) A₃ (n₀+n₀) Z :=
  assembleProgram (S.board_active Y₀ h₀ A₁ B) B.reserve_active e e₀ e₁ hot M₀ B.d clock Q Ψ hΨ

set_option maxHeartbeats 1700000 in
theorem shared_aligned :
    Aligned (S.sharedProgram Y₀ h₀ A₁ B e e₀ e₁ hot M₀ clock Q Ψ hΨ) e e₀ e₁ hot M₀
      (u₀).d (u₀).B.c (boardValues (u₀).B) (u₀).z :=
  assemble_aligned (S.board_active Y₀ h₀ A₁ B) B.reserve_active e e₀ e₁ hot M₀ B.d clock Q Ψ hΨ

theorem shared_scale {γ : Type} [Fintype γ] {b : ℕ}
    (C : S.SharedBoard Y₀ h₀ A₁ N o top R (Fin b × γ)) :
    (S.stage Y₀ h₀ A₁ C seed U₁ hU₁).p.signals.scale =
      (b:ℝ)*S.B.ω₀*Fintype.card γ := by
  apply StageRun.scale_schedule
  intro j
  change (C.B.c j).J.mass = S.B.ω₀
  rw [C.aligned,S.hj]

end Sheet
end
end Erdos137.Price
#print axioms Erdos137.Price.D5.Aligned.basis_main
#print axioms Erdos137.Price.D5.Aligned.xTest_agree
#print axioms Erdos137.Price.StageRun.joined_pure
#print axioms Erdos137.Price.Sheet.shared_aligned
#print axioms Erdos137.Price.Sheet.shared_scale
