import UpFinalDirectRun
namespace Erdos137.FinalStage

open NumberField Finset Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus WindowPrice Profile
open Erdos137.Relative Erdos137.Up Erdos137.Up.Calendar
open Erdos137.Price Erdos137.Price.D5
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Calibration
open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {X Y N M G s : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
  {A : Arrangement hζ V U fee D}
  {o : Option (Whole m k) → ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}

local notation "Γ" => (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕ Coordinates (2*N) (Whole m k))
variable (u : StageRun W A o Z G N s top R)

theorem runCard :
    (Fintype.card (Z × Γ) : ℝ) =
      Fintype.card u.p.B.J * (batch G : ℝ) * Fintype.card Γ := by
  have hm := u.mass
  simp only [u.aligned,u.p.hj,sum_const,card_univ,nsmul_eq_mul] at hm
  have hh : (Fintype.card Z:ℝ) = Fintype.card u.p.B.J * (batch G:ℝ) :=
    mul_right_cancel₀ u.p.B.pos.ne' hm
  rw [Fintype.card_prod,Nat.cast_mul,hh]

set_option maxHeartbeats 2600000 in
def runBudget {C D₀ : ℝ}
    (hG : 1 ≤ (G:ℝ)) (hs : u.p.s = ((G:ℝ)^190)⁻¹)
    (hT : u.p.T = (G:ℝ)^250) (hHfull : u.p.B.H = (G:ℝ)^300)
    (hn : 0 ≤ u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err)
    (hε : u.p.ε + u.p.δ + (u.p.F.work.join u.p.Y).err ≤
      u.p.B.scale * ((G:ℝ)^106))
    (hlo : ∀ j, u.d j ≤ (G:ℝ)^6)
    (hhi : ∀ j, u.d j + R ≤ (G:ℝ)^6)
    (ht : ∀ j, u.p.signals.env.Typed u.p.J (boardValues u.B j))
    (hr : ∀ j, u.A₂.Typed u.p.J (u.z j))
    {J₀ : Type} [Fintype J₀] (b₀ : Module.Basis J₀ ℤ (𝓞 E))
    (hD : 0 ≤ D₀)
    (hw : ∀ j x l, Within b₀ (D₀ * (G:ℝ)^100) (boardValues u.B j x l))
    (hz : ∀ j x l, Within b₀ (D₀ * (G:ℝ)^100) (u.z j x l))
    (hC : 1 + 6 * (Fintype.card Γ:ℝ) * Fintype.card J₀ * (log 3 + D₀) ≤ C * (G:ℝ)^4) :
    u.Budget C := by
  let f₁ := fun x (l : Z × Γ) => boardValues u.B l.1 x l.2
  let f₂ := fun x (l : Z × Γ) => u.z l.1 x l.2
  have hf : u.p.signals.env.Typed u.p.J f₁ := fun _ _ h =>
    funext fun l => congrFun (ht l.1 h) l.2
  have hg : u.A₂.Typed u.p.J f₂ := fun _ _ h =>
    funext fun l => congrFun (hr l.1 h) l.2
  have h0 : 0 ≤ (G:ℝ)^6 := by positivity
  have hd : 0 ≤ D₀ * (G:ℝ)^100 := by positivity
  refine budget_of_raw_bounds u hG hs hT hHfull hn h0 (by linarith)
    (pow_le_pow_right₀ hG (by decide)) hlo hhi u.p.hj u.p.hj f₁ f₂ hf hg
    (fun j t l => t (j,l)) (fun j t l => t (j,l)) (fun _ => rfl) (fun _ => rfl)
    b₀ b₀ hd hd le_rfl le_rfl (runCard u).le (runCard u).le
    (fun x l => hw l.1 x l.2) (fun x l => hz l.1 x l.2) ?_
  have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC
    (by positivity : 0 ≤ (G:ℝ)^106)) u.p.B.scale_pos.le
  linarith only [hε,hx]

end
end Erdos137.FinalStage
open Erdos137.FinalStage
#print axioms runCard
#print axioms runBudget
