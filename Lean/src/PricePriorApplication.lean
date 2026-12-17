import PricePriorSignals
import PricePriorProduct
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [IsGalois ℚ E] [IsTotallyComplex E] [Algebra K E] [IsGalois ℚ K] {M X Z : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {P : Prism v.resPrime E} (hP : P.Lifts)
  {I : Type} [Fintype I] {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)

omit [IsTotallyComplex E] in
theorem plan_plus {G : ℕ} (S : Signals I E X Z G) (aux d : Test E S.env) :
    (S.scheduledPlan hζ V U fee D A (aux + d)).test =
      (S.scheduledPlan hζ V U fee D A aux).test + d := by
  simp only [Signals.scheduledPlan,nowPlan,pool,show_catalog]
  ac_rfl

set_option maxHeartbeats 2300000 in
include hm hg hu hP in
theorem shadow_bound (hz : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0)
    (hc : ∀ i g y, 0 < y → (cutVal t g y (V i) : ℝ) = observe t (V i) g y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u : ℝ, 0 ≤ u ∧
    ∀ {G : ℕ} (B : Signals I E X Z G)
      {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Z → Sector} {J : Sector}
      (F : Group B e H f J) (Y : Stage E F.work.env) (hY : Y.Flat)
      (s T : ℝ) (k N : ℕ), [NeZero N] → v.resPrime.val^k ∣ N →
    C*(1+k*log v.resPrime.val) ≤ s*T → u ≤ s*B.H →
    fixed B f → (∀ j, s*T ≤ s*H j) → e < 1 →
    (∀ i : Parts X Z, ∀ d : ℕ, portion i = 1/(2:ℝ)^d →
      (Calendar.pad G).z ≤ (1-e)^d ∧ levelTop (s*T) d ≤ s*B.H) →
    let S := loaded B F Y hY
    ∀ aux : Test E S.env, aux.Pure → (∃ R, aux = auxiliary B F Y hY + R) →
    let prior := (S.scheduledPlan hζ V U fee D A (aux + (show Test E S.env from rawPrefix B F Y N T))).test
    let residual := (S.scheduledPlan hζ V U fee D A aux).rest
    WarmUB v B.κ (prior.scale s) (residual.scale s)
      (s*(markerBudget hζ V fee D B + entryBudget B J T N) -
        (markerSaving hζ v V fee D B + entrySaving (t:=t) hζ v V B J k)) := by
  obtain ⟨C,hC,u,hu',h⟩ := reduced_signals hζ hm hg hu v hP V U fee D A hz hc
  refine ⟨C,hC,u,hu',?_⟩
  intro G B e H f J F Y hY s T k N _ hN hT hm' hf hH he hh S aux hp ha prior residual
  unfold prior
  rw [plan_plus]
  exact h S s T k N hN hT hm' (raw_output_typed B F Y) aux
    (raw_emits B F Y hY hζ V U fee D A hf aux hp ha hH he hh)
end
end Erdos137.Price
#print axioms Erdos137.Price.shadow_bound
