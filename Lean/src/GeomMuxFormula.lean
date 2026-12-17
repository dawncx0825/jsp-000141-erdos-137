import GeomMuxRoute
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Profile.Existence

/- S §A2–A3, both unperturbed local inequalities on an actual OAI
   window protocol. Only the new edge multipliers are sampled in
   the Gauss arena. The prefix products need no independence. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Finset Filter Real Asymptotic
open scoped Classical BigOperators
variable {K F X J D : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
  [Finite X] [Nonempty X] [Fintype J] [Fintype D]
  {A : Env X} {N : ℕ} (P : Mux K A J D N)

def weights (h T : ℝ) (β : D → Fin (N+1) → ℝ) (u : ℝ)
    (i : D) (x : P.Term i) := edgeScore P h T β i x / u

def trialCost {v : FinPlace K} {κ : ℝ} (h T : ℝ) (β : D → Fin (N+1) → ℝ) (live : Bool)
    (L : ScaledModel v κ) (b : L.I → ℝ) (e : K →+* F) (a : Arena F L.B) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => (wired P e h T live (b k)).bid a (L.lab k).toPriceAt
    (weights P h T β (L.b k))

theorem raw_eq {v : FinPlace K} {κ : ℝ} (h T : ℝ) (β : D → Fin (N+1) → ℝ) (live : Bool)
    (L : ScaledModel v κ) (b : L.I → ℝ) (e : K →+* F) (a : Arena F L.B)
    (ha : ∀ k, a.Generic (L.lab k).toPriceAt) :
    trialCost P h T β live L b e a =
      P.raw h T live L b e a.emb (fun k => (wired P e h T live (b k)).route
        (PowerPrice.vars (P.Assign (b k)) a (weights P h T β (L.b k)))) := by
  unfold trialCost Mux.raw
  congr 1
  exact funext fun k => (wired P e h T live (b k)).price_eq (ha k)
    (weights P h T β (L.b k)) (f := 0) (fun _ => rfl)

theorem both (v : FinPlace K) (κ : ℝ) {h : ℝ} (hh : 0 < h)
    (β : D → Fin (N+1) → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (live : Bool)
      (L : ScaledModel v κ) (b : L.I → ℝ), (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ (e : K →+* F) (a : Arena F L.B), a.emb.comp e = L.emb →
      (∀ k, a.Generic (L.lab k).toPriceAt) →
      |trialCost P h T β live L b e a - P.baseline h T L b -
        const L.u ((if live then P.cost L 0 else 0) - P.correction v κ β)| ≤
        const L.u ε := by
  have := Cone.costs
  have := bose
  have := profiles
  filter_upwards [(sensorFormula P).1 v κ hh 0 β he] with T hT
  intro live L b hb e a he ha
  rw [raw_eq P h T β live L b e a ha]
  exact hT live L b hb e a.emb he _ (fun k => norm_route P (L.lab k).av
    e h T live (b k) (L.b k) β _ (PowerPrice.av_vars (ha k) _))

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.both
