import PricePriorReduce
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [IsGalois ℚ E] [Algebra K E] [IsGalois ℚ K] {M X Z : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {P : Prism v.resPrime E} (hP : P.Lifts)
  {I : Type} [Fintype I] {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
  {G : ℕ} (S : Signals I E X Z G)

def markerBudget :=
  ∑ j, S.ω j * batch G * ((packet hζ 1 t (cells hζ V fee D j)).B * S.H)

def markerSaving :=
  ∑ j, S.ω j * batch G * (atPlace hζ 1 t (cells hζ V fee D j) v.mathlib / Up.factor j)

def entryBudget (J : Sector) (T : ℝ) (N : ℕ) :=
  Fintype.card (S.J × Fin (batch G)) * J.mass * (Fintype.card I * (T * log (Nat.card (ModO E N))))

def entrySaving (J : Sector) (k : ℕ) :=
  Fintype.card (S.J × Fin (batch G)) * J.mass *
    ((∑ i, (packet hζ 1 t (V i)).R) * (k * log v.resPrime.val))

variable [IsTotallyComplex E]

set_option maxHeartbeats 2000000 in
include hm hg hu hP in
theorem reduced_signals (hz : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0)
    (hc : ∀ i g y, 0 < y → (cutVal t g y (V i) : ℝ) = observe t (V i) g y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u : ℝ, 0 ≤ u ∧
    ∀ {G : ℕ} (S : Signals I E X Z G) (s T : ℝ) (k N : ℕ), [NeZero N] →
    v.resPrime.val^k ∣ N → C*(1+k*log v.resPrime.val) ≤ s*T → u ≤ s*S.H →
    ∀ {J : Sector} {x : S.J × Fin (batch G) → I → S.S → 𝓞 E}
      (hx : ∀ j i, S.env.Typed J (x j i)) (aux : Test E S.env),
    let B := S.scheduledPlan hζ V U fee D A aux
    (∀ L : ScaledModel v S.κ, ∀ W : World L.series, ∀ y, W.Sees ((B.test.scale s).read L) y →
      ∀ j i g e, 0 < A.orders i g e →
        Emits L W g⁻¹ J ((A.m.band e).scale S.κ S.hk) (A.orders i g e) (s*T)
          (fun n w => x j i (y n w))) →
    WarmUB v S.κ ((B.test + ∑ j, ∑ i, typedPrefix (hx j i) T N).scale s) (B.rest.scale s)
      (s*(markerBudget hζ V fee D S + entryBudget S J T N) -
        (markerSaving hζ v V fee D S + entrySaving (t:=t) hζ v V S J k)) := by
  obtain ⟨C,hC,h⟩ := prior_entries A hP hc
  obtain ⟨u,hu',h'⟩ := base_windows_ub hζ hm hg hu v hP V U fee D A hz
  refine ⟨C,hC,u,hu',?_⟩
  intro G S s T k N _ hN ht hn J x hx aux B he
  have hp := h k N hN (s*T) ht S.hk hx _ he
  have hw : WarmUB v S.κ (B.test.scale s) (B.rest.scale s)
      (s*markerBudget hζ V fee D S - markerSaving hζ v V fee D S) := by
    have hh := (h' S (s*S.H) hn).above (B.rest.scale s)
    rw [add_zero,← scheduled_split hζ V U fee D A S aux s] at hh
    unfold markerBudget markerSaving
    rw [mul_sum,← sum_sub_distrib]
    convert hh using 1
    exact sum_congr rfl fun i _ => by ring
  simp only [map_add,map_sum,typedPrefix,Test.tap,Test.scale_run]
  convert hp.rebate hw using 1
  all_goals try rfl
  unfold entryBudget entrySaving
  ring
end
end Erdos137.Price
#print axioms Erdos137.Price.reduced_signals
