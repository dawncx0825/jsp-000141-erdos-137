import GeomMuxBridge
import OAI.NumberTheory.Beal.WindowProtocol.Main
import OAI.NumberTheory.Beal.WindowProtocol.Near
import OAI.NumberTheory.Beal.Gauss.Calm

/- Adapted from OpenAI math d8a83e95 (Apache 2.0),
   OAI/NumberTheory/Beal/{WindowProtocol/Main,PowerPrice/Zoom}.lean.
   The Gauss cold limit and Fatou argument below apply to a routed
   trial. The conclusion keeps the actual index of the experiment. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Finset Filter Asymptotic
open scoped Classical BigOperators

variable {K F X J D : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
  [Finite X] [Nonempty X] [Fintype J] [Fintype D]
  {A : Env X} {N : ℕ} (P : Mux K A J D N)
  {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)

def cold (T : ℝ) : Asymptotic Z.U :=
  mk Z.U fun j => (chain (merge P e 1 T true (Z.b j))).cold S (slope P 1 T 0 (Z.b j))

def warm {v : FinPlace K} {κ : ℝ} (_hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) : Asymptotic Z.U :=
  mk Z.U fun j => (chain (merge P e 1 T true (Z.b j))).bid S.arena (S.lab (Z.pr z j))
    (slope P 1 T 0 (Z.b j))

theorem cold_eq (hs : S.Valid) (v₀ : FinPlace K) (T : ℝ) :
    cold P Z T = mergedCost P 1 T 0 true (Z.coldLab v₀) (fun k => Z.b k) e S.arena :=
  mk_eq.mpr (Z.loss_cold hs v₀ (fun n => (chain (merge P e 1 T true n)).trial)
    (fun n => PowerPrice.extend _ (slope P 1 T 0 n) 0))

variable {v : FinPlace K} {κ : ℝ}

def base (v₀ : FinPlace K) (T : ℝ) : Asymptotic Z.U :=
  P.baseline 1 T (Z.coldLab v₀) (fun k => Z.b k)

omit [Finite X] [Nonempty X] in
theorem bench (hs : S.Valid) (v₀ : FinPlace K) (hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) :
    base P Z v₀ T =
      P.baseline 1 T (Z.thermalLab hk z) (fun k => Z.b k) := by
  have := Cone.costs
  have := univBose
  change Asymptotic.mk Z.U (fun k =>
      P.baseCost 1 T (Z.b k) (fun I => ((Z.coldLab v₀).lab k).μ I (Z.b k))) =
    Asymptotic.mk Z.U (fun k =>
      P.baseCost 1 T (Z.b k) (fun I => ((Z.thermalLab hk z).lab k).μ I (Z.b k)))
  apply congrArg
  funext k
  have he := UnivBose.μ_eq hs (Z.t_pos k) (div_pos hk (Z.b_pos_real k))
    (Z.cold v₀ k) (Z.pr z k)
    ((Z.coldLab v₀).lab k) ((Z.thermalLab hk z).lab k) rfl rfl
  erw [he]
  rfl

theorem point (hs : S.Valid) (v₀ v : FinPlace K) (hk : 0 < κ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (cold P Z T - warm P Z hk z T)
        (P.cost (Z.coldLab v₀) 0 - P.cost (Z.thermalLab hk z) 0 + P.dues κ v) ε := by
  filter_upwards [merged_both (F := F) P v₀ 0 one_pos 0 (half_pos he),
    merged_both (F := F) P v κ one_pos 0 (half_pos he)] with T hc hw
  intro z
  have c : Near (cold P Z T - base P Z v₀ T)
      (P.cost (Z.coldLab v₀) 0) (ε/2) := by
    rw [cold_eq P Z hs v₀]
    have hi := hc true (Z.coldLab v₀) (fun k => Z.b k)
      ⟨1, one_pos, fun _ => (one_mul _).symm⟩ e S.arena rfl (fun k => S.generic_lab (Z.cold v₀ k))
    simp [Mux.correction] at hi
    exact hi
  have w : Near (warm P Z hk z T - base P Z v₀ T)
      (P.cost (Z.thermalLab hk z) 0 - P.dues κ v) (ε/2) := by
    have h : P.correction v κ 0 = P.dues κ v := by simp [Mux.correction, Mux.dues, Win.slope]
    rw [← h,bench P Z hs v₀ hk z]
    exact hw true (Z.thermalLab hk z) (fun k => Z.b k)
      ⟨1, one_pos, fun _ => (one_mul _).symm⟩ e S.arena rfl (fun k => S.generic_lab (Z.pr z k))
  rw [sub_add]
  exact c.diff w

def loss (S : Gauss.System e) (v : FinPlace K) (κ T : ℝ) (b : ℕ) : ℝ :=
  S.mean v (κ / b) (S.loss (chain (merge P e 1 T true b)).trial
    (PowerPrice.extend _ (slope P 1 T 0 b) 0))

theorem transfer (hs : S.Valid) (v₀ : FinPlace K) (V : Finset (FinPlace K)) (hk : 0 < κ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ᶠ k in Z.U, ∀ v ∈ V,
      P.cost (Z.coldLab v₀) 0 - Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0) +
        P.dues κ v ≤ loss P S v κ T (Z.b k) + ε := by
  have := Cone.costs
  have := bose
  have := profiles
  filter_upwards [V.eventually_all.mpr fun v _ => point P Z hs v₀ v hk (half_pos he)]
    with T hT
  refine V.eventually_all.mpr fun v hv => ?_
  let g (z : Z.Z v κ) :=
    P.cost (Z.coldLab v₀) 0 - P.cost (Z.thermalLab hk z) 0 + P.dues κ v - ε/2
  have hb : Mean.Bdd g := by
    obtain ⟨M,h⟩ := (sensorFormula P).2 v κ 0
    exact (((Mean.Bdd.const _).sub ⟨M,fun _ => h _⟩).add (.const _)).sub (.const _)
  let f (j : Z.I) : S.Ω v (κ / Z.b j) → ℝ :=
    S.loss (chain (merge P e 1 T true (Z.b j))).trial (PowerPrice.extend _ (slope P 1 T 0 (Z.b j)) 0)
  have ht (j) : 0 < κ / Z.b j := div_pos hk (Z.b_pos_real j)
  have hl (z : Z.Z v κ) : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in Z.U, g z ≤ f j (Z.pr z j) + δ := by
    have h : const Z.U (g z) ≤ cold P Z T - warm P Z hk z T := (hT v hv z).lower
    rw [cold,warm,← mk_const,← mk_sub] at h
    exact mk_le.mp h
  filter_upwards [Z.fatou f (fun j => hs.bdd _ _ _ (ht j)) (fun j => hs.nonneg _ _ (ht j))
    hb hl _ (half_pos he)] with k h
  change Z.mean v κ g ≤ loss P S v κ T (Z.b k) + ε/2 at h
  simp only [g,Mean.add,Mean.sub,Mean.const] at h
  linarith only [h]

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.point
#print axioms Erdos137.Relative.Multiplex.transfer
