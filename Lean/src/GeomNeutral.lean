import GeomGraph
import OAI.NumberTheory.Beal.NeutralSubstitution.Balance
import OAI.NumberTheory.Beal.WindowPrice.System

/- Neutral substitution, using the balance lemma of OpenAI math d8a83e95,
OAI/NumberTheory/Beal/NeutralSubstitution/Balance.lean (Apache 2.0).
The price of a joint group is an explicit proof obligation. -/
namespace Erdos137.Relative
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Filter Finset NumberField
open NeutralSubstitution (balance charge charge_pos)
open scoped Classical BigOperators
noncomputable section

variable {E : Type} [Field E] [NumberField E]

/-- A fixed finite experiment. All prices below use this same system.
The thermal target can be a different test at each place in S. -/
structure Reading (E : Type) [Field E] [NumberField E] where
  X : Type
  [finite : Finite X]
  [nonempty : Nonempty X]
  env : Env X
  κ : ℝ
  κ_pos : 0 < κ
  scale : ℝ
  scale_pos : 0 < scale
  S : Finset (FinPlace E)
  neutral : Test E env
  discounted : Test E env
  flagged : FinPlace E → Test E env
  budget : ℝ

attribute [local instance] Reading.finite Reading.nonempty

section
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- Unnormalized archimedean payment. This is a proposition on the
specified test and budget, with no automatic joint-fee instance. -/
def WindowPF (P : WindowPrice.System E) (κ : ℝ) (t : Test E A) (F : ℝ) : Prop :=
  ∀ V : Finset (FinPlace E), t.Covered V →
    (∑ v ∈ V, v.place.weight * (P.C.cost t - (P.W v κ).cost t)) ≤
      P.C.cost (t.discount κ) - P.C.cost t + F

theorem ordinaryPF (P : WindowPrice.System E) {κ : ℝ} (hk : 0 < κ) (t : Test E A) :
    WindowPF P κ t (κ*t.fee) :=
  fun _ h => P.pf hk h

omit [Finite X] [Nonempty X] in
private theorem large_cover (t : Test E A) :
    ∀ᶠ V : Finset (FinPlace E) in atTop, t.Covered V := by
  induction t using Test.induct2 with
  | zero => simp [Test.Covered]
  | tap => simp [Test.Covered]
  | win w =>
    have h : ∀ᶠ v : FinPlace E in cofinite, v.abv w.d = 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_one (by exact_mod_cast w.ne))
    filter_upwards [eventually_ge_atTop (eventually_cofinite.mp h).toFinset] with V hV
    simp only [Test.Covered, Test.all_win]
    exact fun v hv => of_not_not fun hn =>
      hv (hV ((eventually_cofinite.mp h).mem_toFinset.mpr hn))
  | add x y hx hy =>
    filter_upwards [hx,hy] with V h k
    exact (Test.all_add ..).mpr ⟨h,k⟩
end

namespace Reading
variable (P : WindowPrice.System E) (R : Reading E)

def cold := P.C.cost R.neutral
def disc := P.C.cost R.discounted
def warm (v : FinPlace E) := (P.W v R.κ).cost (R.flagged v)
def change := (R.disc P - R.cold P) / R.scale
def fee := R.budget / R.scale
def loss := (∑ v ∈ R.S, v.place.weight * (R.cold P - R.warm P v)) / R.scale

/-- The auxiliary test may depend on the requested accuracy. C may
depend on the outer discount error, but must be fixed before ε. -/
def Supplies : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε : ℝ, 0 < ε → ∃ (L : ℝ) (star : Test E R.env) (r : FinPlace E → ℝ),
    1 ≤ L ∧
    (R.cold P - P.C.cost star)*L ≤ ε ∧
    P.C.cost (star.discount R.κ) ≤ R.disc P + η ∧
    WindowPF P R.κ star (R.budget + ε) ∧
    (∀ v ∈ R.S, (P.W v R.κ).cost star ≤ R.warm P v) ∧
    (∀ v, 0 ≤ r v) ∧
    (∀ W : Finset (FinPlace E), ∑ v ∈ W, v.place.weight * r v ≤ C*L) ∧
    (∀ v ∉ R.S, (P.W v R.κ).cost star ≤ r v * R.cold P + (1-r v)*P.C.cost star)

theorem neutral_bound (h : R.Supplies P) : R.loss P ≤ R.change P + R.fee := by
  unfold loss change fee
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ R.scale_pos.le
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨C,hC,aux⟩ := h (δ/2) (by positivity)
  let n (v : FinPlace E) := v.place.weight
  have hn : ∀ v, 0 ≤ n v := fun v => v.place.weight_pos.le
  have hc := charge_pos n hn R.S ∅ hC
  let ε := (δ/2) / charge n R.S ∅ C
  have hε : 0 < ε := div_pos (half_pos hδ) hc
  obtain ⟨L,T,r,hL,hgap,hd,hpf,hs,hr,hcost,hcool⟩ := aux ε hε
  obtain ⟨V,hV,hSV⟩ := ((large_cover T).and (eventually_ge_atTop R.S)).exists
  have hb := balance n hn (S:=R.S) (H:=∅) (V:=V)
    (by simp) hSV (empty_subset _) (cdisc:=R.disc P + δ/2)
    (w:=fun v => (P.W v R.κ).cost T) (wf:=R.warm P) (w0:=R.warm P)
    (fee:=R.budget) hε hL hgap
    ((hpf V hV).trans (by linarith only [hd])) hs
    (by simp) hr hcost (fun v hv _ => hcool v hv)
  rw [sum_empty,add_zero,show ε*charge n R.S ∅ C = δ/2 from div_mul_cancel₀ _ hc.ne'] at hb
  exact hb.trans_eq (by ring)

end Reading

/-- The three numerical estimates that still have to be realized by
a common calibration, in addition to the auxiliary tests above. -/
def Calibrations (P : WindowPrice.System E) (volume flags det blocks leaf contact rank : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (k : ℕ) (R : Fin (k+1) → Reading E) (width avgLogP oldCost : ℝ),
    (∀ l, (R l).Supplies P) ∧
    (𝔼 l, (R l).change P) ≤ -(width-avgLogP)*rank + blocks + η ∧
    (𝔼 l, (R l).fee) ≤ width*rank + leaf + oldCost + η ∧
    oldCost + avgLogP*rank + volume - flags - det - contact - η ≤ (𝔼 l, (R l).loss P)

theorem graphOfCalibration {P : WindowPrice.System E} {v f d b l c r : ℝ}
    (h : Calibrations P v f d b l c r) : GraphTests v f d b l c r := by
  intro η hη
  obtain ⟨k,R,w,p,o,hs,h₁,h₂,h₃⟩ := h η hη
  exact ⟨k,fun i => (R i).loss P,fun i => (R i).change P,fun i => (R i).fee,
    w,p,o,fun i => (R i).neutral_bound P (hs i),h₁,h₂,h₃⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.ordinaryPF
#print axioms Erdos137.Relative.graphOfCalibration
