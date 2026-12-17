import GeomMuxFormula
import OAI.NumberTheory.Beal.WindowProtocol.Fee

/- Mixed protocols. Marker columns still use precisely the edge
   variables. An ordinary column requesting a positive discount needs
   one extra coordinate, common to the signal slots but absent from
   every noise term. Its initial weight is zero. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Finset Filter Real Asymptotic
open scoped Classical BigOperators
variable {K F X J D : Type} [Field K] [Field F] [CharZero F] [IsAlgClosed F]
  {A : Env X} {N : ℕ} (P : Mux K A J D N)

def reserve (i : D) : P.Term i := (0,some ⟨_,(P.win i).cut.mem_parts⟩)

def mixPath (i : D) (t : P.Term i) : Finset (P.Term i) :=
  if t.2.isSome ∨ (P.win i).tau = 0 then path P i t else insert (reserve P i) (path P i t)

def mixScore (h T κ : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) :=
  if t = reserve P i then -(P.discount κ i) else edgeScore P h T β i t

theorem reserve_free (i : D) (t : P.Term i) : reserve P i ∉ path P i t := by
  simp [path,reserve]

theorem mix_sum (h T κ : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) :
    (∑ x ∈ mixPath P i t, mixScore P h T κ β i x) = P.score h T (P.discount κ) β i t := by
  have he : (∑ x ∈ path P i t, mixScore P h T κ β i x) = P.score h T 0 β i t := by
    refine Eq.trans (sum_congr rfl ?_) (sum_path P h T β i t)
    intro x hx
    have hx' : x ≠ reserve P i := by
      intro he
      subst x
      exact reserve_free P i t hx
    simp only [mixScore,ite_eq_right hx']
  unfold mixPath
  split
  · next hp =>
    rw [he]
    rcases hp with ht|ht <;> simp [Mux.score,Mux.discount,ht]
  · next hp =>
    rw [sum_insert (reserve_free P i t),he]
    simp [mixScore,Mux.score,(not_or.mp hp).1]
    ring

variable [Fintype J] [Fintype D]
def mixed (e : K →+* F) (h T : ℝ) (live : Bool) (b : ℝ) : Wired F (P.Assign b) P.Term where
  toRig := P.rig e h T live b
  path := mixPath P

def mixSlope (h T κ : ℝ) (β : D → Fin (N+1) → ℝ) (u : ℝ) (i : D) (t : P.Term i) :=
  mixScore P h T κ β i t / u

theorem mix_norm {B : Type} [Field B] (v : AbsoluteValue B ℝ)
    (e : K →+* F) (h T κ : ℝ) (live : Bool) (b u : ℝ)
    (β : D → Fin (N+1) → ℝ) (z : ∀ i, P.Term i → B)
    (hz : ∀ i x, v (z i x) = exp (-(mixSlope P h T κ β u i x)))
    (i : D) (t : P.Term i) :
    v ((mixed P e h T live b).route z i t) = exp (-(P.score h T (P.discount κ) β i t / u)) := by
  change v (∏ x ∈ mixPath P i t, z i x) = _
  simp_rw [map_prod,hz,mixSlope,← Real.exp_sum,sum_neg_distrib,← sum_div,mix_sum]

variable [NumberField K] [Finite X] [Nonempty X]
def mixBid {v : FinPlace K} {θ : ℝ} (h T κ : ℝ) (β : D → Fin (N+1) → ℝ) (live : Bool)
    (L : ScaledModel v θ) (b : L.I → ℝ) (e : K →+* F) (a : Arena F L.B) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => (mixed P e h T live (b k)).bid a (L.lab k).toPriceAt
    (mixSlope P h T κ β (L.b k))

theorem mix_both (v : FinPlace K) (θ κ : ℝ) {h : ℝ} (hh : 0 < h)
    (β : D → Fin (N+1) → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (live : Bool)
      (L : ScaledModel v θ) (b : L.I → ℝ), (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ (e : K →+* F) (a : Arena F L.B), a.emb.comp e = L.emb →
      (∀ k, a.Generic (L.lab k).toPriceAt) →
      |mixBid P h T κ β live L b e a - P.baseline h T L b -
        const L.u ((if live then P.cost L (P.discount κ) else 0) - P.correction v θ β)| ≤
        const L.u ε := by
  have := Cone.costs
  have := bose
  have := profiles
  filter_upwards [(sensorFormula P).1 v θ hh (P.discount κ) β he] with T hT
  intro live L b hb e a he ha
  let z (k : L.I) := PowerPrice.vars (P.Assign (b k)) a (mixSlope P h T κ β (L.b k))
  have eq : mixBid P h T κ β live L b e a =
      P.raw h T live L b e a.emb (fun k => (mixed P e h T live (b k)).route (z k)) := by
    unfold mixBid Mux.raw
    congr 1
    exact funext fun k => (mixed P e h T live (b k)).price_eq (ha k)
      (mixSlope P h T κ β (L.b k)) (f := 0) (fun _ => rfl)
  rw [eq]
  exact hT live L b hb e a.emb he _ (fun k => mix_norm P (L.lab k).av e h T κ live
    (b k) (L.b k) β _ (PowerPrice.av_vars (ha k) _))

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.mix_sum
#print axioms Erdos137.Relative.Multiplex.mix_both
