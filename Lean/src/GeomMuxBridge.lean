import GeomMuxMerge
import GeomMuxFormula
import GeomEdgeFinish

/- Direct application of both sides of the OAI sensor formula to the
   same chain trial as the deformed comparison. All unperturbed prefix
   variables are evaluated in situ in that trial's Gauss arena. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Finset Filter Real Asymptotic
open scoped Classical BigOperators
variable {K F X J D : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
  [Finite X] [Nonempty X] [Fintype J] [Fintype D]
  {A : Env X} {N : ℕ} (P : Mux K A J D N)

def mergedCost {v : FinPlace K} {κ : ℝ} (h T : ℝ) (β : D → Fin (N+1) → ℝ) (live : Bool)
    (L : ScaledModel v κ) (b : L.I → ℝ) (e : K →+* F) (a : Arena F L.B) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => (chain (merge P e h T live (b k))).bid a (L.lab k).toPriceAt
    (slope P h T β (L.b k))

theorem merged_both (v : FinPlace K) (κ : ℝ) {h : ℝ} (hh : 0 < h)
    (β : D → Fin (N+1) → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (live : Bool)
      (L : ScaledModel v κ) (b : L.I → ℝ), (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ (e : K →+* F) (a : Arena F L.B), a.emb.comp e = L.emb →
      (∀ k, a.Generic (L.lab k).toPriceAt) →
      |mergedCost P h T β live L b e a - P.baseline h T L b -
        const L.u ((if live then P.cost L 0 else 0) - P.correction v κ β)| ≤
        const L.u ε := by
  have := Cone.costs
  have := bose
  have := profiles
  filter_upwards [(sensorFormula P).1 v κ hh 0 β he] with T hT
  intro live L b hb e a he ha
  let z (k : L.I) := (chain (merge P e h T live (b k))).route
    (PowerPrice.vars (P.Assign (b k)) a (slope P h T β (L.b k)))
  have heq : mergedCost P h T β live L b e a =
      P.raw h T live L b e a.emb (fun k => duplicate P (z k)) := by
    unfold mergedCost Mux.raw
    congr 1
    funext k
    exact ((chain (merge P e h T live (b k))).price_eq (ha k)
      (slope P h T β (L.b k)) (f := 0) (fun _ => rfl)).trans
        (merge_cost P e h T live (b k) _ a.emb (z k))
  rw [heq]
  exact hT live L b hb e a.emb he _ (fun k => merge_route P
    (e := e) (live := live) (b := b k) β (ha k))

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.merged_both
