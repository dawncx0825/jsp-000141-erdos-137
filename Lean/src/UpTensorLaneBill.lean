import UpTensorLanes
import UpTensorCoordinate
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open scoped Classical BigOperators
noncomputable section
variable {P : Type} [DecidableEq P] {m : P → ℕ} (p : P) (t : Fin (m p))

variable {K Y : Type} [Field K] [NumberField K] [Fintype P]
    (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))

variable [Fintype Y] [Nonempty Y] {A : Env Y} {b : ℕ} (c : Fin b → Cut)
    (Φ : Fin b → (Word m → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
    (ha : ∀ u i, A.Typed (c u).J (datum (Φ u) i))


variable (T : Test K A) (W : WindowPrice.System K)
  (D : ℝ) (step : ∀ i, Fin (m i) → ℝ)

def laneBase (g : OtherWords p t) := D + ∑ u ∈ univ.erase p, step u (g.val u)

def priorDepth (w : Word m) := D + ∑ u, step u (w u)

theorem lane_prior (hz : ∀ i, step p i = 0) (g : OtherWords p t) (i : Fin (m p)) :
    priorDepth D step (plainWords p t (g,i)) = laneBase p t D step g := by
  unfold priorDepth laneBase
  rw [← sum_erase_add _ _ (mem_univ p),hz,add_zero]
  refine congrArg (D + ·) (sum_congr rfl fun u hu => ?_)
  rw [plain_off p t g i u (mem_erase.mp hu).1]

def laneTest (h : Fin (m p) → ℝ) :=
  T + rowTest (fun a : Fin b × OtherWords p t => c a.1)
    (fun a i => primingForm p t M (Φ a.1) a.2 (M p i))
    (fun a i => (priming_typed p t M c Φ ha a.1 a.2 (M p i)).mono (c a.1).le)
    (fun a i => laneBase p t D step a.2 + h i)

variable [IsGalois ℚ K] [Profiles] [∀ i, Nonempty (Fin (m i))] [NeZero (m p)]

theorem lane_cost {ω : ℝ} (hb : 0 < b) (hw : 0 < ω) (base : ℝ)
    (hz : ∀ i, step p i = 0) (h : Fin (m p) → ℝ) :
    (m p:ℝ) * (measured M c Φ ha T W ω base
      (fun w => priorDepth D step w + h (w p)) + base) =
    W.C.cost (laneTest p t M c Φ ha T D step h) /
      (b*ω*Fintype.card (OtherWords p t)) := by
  have hd (g) (i) :
      priorDepth D step (plainWords p t (g,i)) + h (plainWords p t (g,i) p) =
        laneBase p t D step g + h i := by rw [lane_prior p t D step hz,plain_at]
  have hγ : Nonempty (OtherWords p t) :=
    ⟨((plainWords p t).symm (Classical.arbitrary (Word m))).1⟩
  have hn : 0 < m p := NeZero.pos _
  unfold measured laneTest
  rw [sub_add_cancel,pack_lanes p t M c Φ ha T _ _ h hd,
    ← Fintype.card_congr (plainWords p t),Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp

variable {α β : Type} (R : Ledger K P α β m) (N : ℕ)
    (r : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)

/-- Exact discrepancy of a one-position change, before the prefix average.
The two measured costs use the same prior, with no assumption on its price. -/
theorem lane_discrepancy {ω : ℝ} (hb : 0 < b) (hw : 0 < ω) (base : ℝ)
    (hz : ∀ i, step p i = 0) (h : Fin (m p) → ℝ)
    (k : ℕ) (M' : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
    (hm : ∀ i, IsUnit (M i)) (hm' : ∀ i, IsUnit (M' i))
    (hr : ∀ σ, 0 < r σ) (hs : ∀ σ i a, 0 < S σ i a)
    (hq : ∀ u ∈ R.U, ∀ a ∈ R.slots u, ∀ l, R.q u a l ≤ N)
    (heq : ∀ i, i ≠ p → M i = M' i) :
    let d := priorDepth D step
    let d' := fun w : Word m => d w + h (w p)
    let scale := (b:ℝ)*ω*Fintype.card (OtherWords p t)
    W.C.cost (laneTest p t M c Φ ha T D step h) / scale -
      W.C.cost (laneTest p t M' c Φ ha T D step 0) / scale -
      mainBill h (fun i => offsetPrice M R N r S p k + ∑ σ, gamma M S σ p i)
        (localJet M R N p) =
    (m p:ℝ) * ((measured M c Φ ha T W ω base d' -
      measured M' c Φ ha T W ω base d) -
        (price (expected M R N r S k) d' - price (expected M' R N r S k) d)) := by
  have hγ : Nonempty (OtherWords p t) :=
    ⟨((plainWords p t).symm (Classical.arbitrary (Word m))).1⟩
  have h₁ := lane_cost p t M c Φ ha T W D step hb hw base hz h
  have h₂ := lane_cost p t M' c Φ ha T W D step hb hw base hz 0
  simp only [Pi.zero_apply,add_zero] at h₂
  have h₃ := one_coordinate M R N r S p (plainWords p t) (plain_at p t)
    (fun j i u hu => (plain_off p t j i u hu).trans (plain_off p t j 0 u hu).symm)
    k M' hm hm' hr hs hq heq D step hz h
  dsimp only
  rw [← h₁,← h₂,← h₃]
  unfold priorDepth
  ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.lane_prior
#print axioms Erdos137.Calibration.lane_cost
#print axioms Erdos137.Calibration.lane_discrepancy
