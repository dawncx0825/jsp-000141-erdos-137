import GeomEdgeIntegral
import GeomMuxBaseline
import GeomMuxSplit
import GeomMuxLocal
import OAI.NumberTheory.Beal.Asymptotic
import GeomNodeDense
import GeomHermiteBound
import GeomScoreCold
import OAI.NumberTheory.Beal.Gauss.Calm
import OAI.NumberTheory.Beal.ProbeCalculus.Partition
import OAI.NumberTheory.Beal.Sensor.Depth
import OAI.NumberTheory.Beal.Sensor.Measure
import OAI.NumberTheory.Beal.Sensor.Reduction
import OAI.NumberTheory.Beal.Sensor.Account
import OAI.NumberTheory.Beal.Sensor.Send
import GeomCascadePower

/- Arbitrary polynomial routings over the same sensor alphabet.
   The index type can include spare coordinates, it can implement
   splitting or merging, and paths need not have equal lengths.
   Adapted from OpenAI math d8a83e95 (Apache 2.0),
   OAI/NumberTheory/Beal/{WindowProtocol/Main,PowerPrice/{Zoom,Loss}}.lean. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Finset Filter Asymptotic
open scoped Classical BigOperators

variable {K F X J D : Type} [Field K] [Field F] [CharZero F] [IsAlgClosed F]
  {A : Env X} {N : ℕ} (P : Mux K A J D N)

/-- The slot map is not assumed injective. Only the sums of initial
    weights along the occupied paths matter in the undeformed trial. -/
structure Routing where
  ι : D → Type
  [fi : ∀ i, Fintype (ι i)]
  slot : ∀ i, P.Term i → ι i
  path : ∀ i, ι i → Finset (ι i)
  weight : ℝ → ∀ i, ι i → ℝ
  exactSum : ∀ T i t, ∑ x ∈ path i (slot i t), weight T i x = P.score 1 T 0 0 i t

attribute [instance] Routing.fi

def split : Routing P where
  ι := P.Term
  slot _ := id
  path := mixPath P
  weight T := mixScore P 1 T 0 0
  exactSum T i t := by
    have he : P.discount 0 = 0 := by funext i; simp [Mux.discount]
    simpa only [he,id] using mix_sum P 1 T 0 0 i t

def joined : Routing P where
  ι _ := Fin (N+1)
  slot _ := Prod.fst
  path _ := Iic
  weight T i := increment (baseScore P 1 T 0 i)
  exactSum T i t := by simp [sum_increment,baseScore,Mux.score]

namespace Routing
variable {P} (R : Routing P)
  [Fintype J] [Fintype D]

def experiment (e : K →+* F) (T b : ℝ) : Wired F (P.Assign b) R.ι where
  env := (P.rig e 1 T true b).env
  tap := (P.rig e 1 T true b).tap
  tap_zero := (P.rig e 1 T true b).tap_zero
  top := (P.rig e 1 T true b).top
  coeff i j x := ∑ t : P.Term i, if R.slot i t = j then (P.rig e 1 T true b).coeff i t x else 0
  integral i j x := by
    change _ ∈ integralClosure ℤ F
    refine sum_mem fun t _ => ?_
    split
    · exact (P.rig e 1 T true b).integral _ _ _
    · exact zero_mem _
  path := R.path

variable {B : Type} [Field B]
def feed (z : ∀ i, R.ι i → B) (i : D) (t : P.Term i) := z i (R.slot i t)

theorem signal (e : K →+* F) (T b : ℝ) (σ : F →+* B) (z : ∀ i, R.ι i → B) :
    (R.experiment e T b).signal σ z = (P.rig e 1 T true b).signal σ (R.feed z) := by
  funext i x
  change (∑ j, z i j * σ (∑ t : P.Term i,
    if R.slot i t = j then (P.rig e 1 T true b).coeff i t x else 0)) = _
  simp only [map_sum,Finset.mul_sum]
  rw [sum_comm]
  simp [apply_ite (⇑σ),PowerPrice.Rig.signal,feed]

variable [Finite X] [Nonempty X]
omit [Nonempty X] in
theorem price (e : K →+* F) (T b : ℝ) (p : PriceAt B) (σ : F →+* B)
    (z : ∀ i, R.ι i → B) (f : D → ℕ → ℝ) :
    (R.experiment e T b).charge p σ z f =
      (P.rig e 1 T true b).charge p σ (R.feed z) f := by
  unfold PowerPrice.Rig.charge PowerPrice.Rig.body PowerPrice.Rig.leg
  rw [signal]
  rfl

def w (T b : ℝ) (i : D) (x : R.ι i) := R.weight T i x / b

omit [Finite X] [Nonempty X] in
theorem norm {e : K →+* F} {T b u : ℝ} {a : Arena F B} {p : PriceAt B} (ha : a.Generic p)
    (i : D) (t : P.Term i) :
    p.av (R.feed ((R.experiment e T b).route
      (PowerPrice.vars (P.Assign b) a (R.w T u))) i t) = Real.exp (-(P.score 1 T 0 0 i t / u)) := by
  change p.av (∏ j ∈ R.path i (R.slot i t), PowerPrice.vars (P.Assign b) a (R.w T u) i j) = _
  rw [map_prod]
  simp_rw [PowerPrice.av_vars ha,w,← Real.exp_sum,sum_neg_distrib,← sum_div,R.exactSum]

variable [NumberField K]
def bill {v : FinPlace K} {κ : ℝ} (T : ℝ) (L : ScaledModel v κ) (b : L.I → ℝ)
    (e : K →+* F) (a : Arena F L.B) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => (R.experiment e T (b k)).bid a (L.lab k).toPriceAt (R.w T (L.b k))

theorem both (v : FinPlace K) (κ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (L : ScaledModel v κ) (b : L.I → ℝ), (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ (e : K →+* F) (a : Arena F L.B), a.emb.comp e = L.emb →
      (∀ k, a.Generic (L.lab k).toPriceAt) →
      Near (R.bill T L b e a - P.baseline 1 T L b) (P.cost L 0 - P.dues κ v) ε := by
  have := Cone.costs
  have := bose
  have := profiles
  filter_upwards [(sensorFormula P).1 v κ one_pos 0 0 he] with T hT
  intro L b hb e a he ha
  let z (k : L.I) := (R.experiment e T (b k)).route
    (PowerPrice.vars (P.Assign (b k)) a (R.w T (L.b k)))
  have heq : R.bill T L b e a =
      P.raw 1 T true L b e a.emb (fun k => R.feed (z k)) := by
    unfold bill Mux.raw
    congr 1
    funext k
    exact ((R.experiment e T (b k)).price_eq (ha k)
      (R.w T (L.b k)) (f := 0) (fun _ => rfl)).trans
        (R.price e T (b k) _ a.emb (z k) 0)
  have hc : P.correction v κ 0 = P.dues κ v := by simp [Mux.correction, Mux.dues, Win.slope]
  rw [heq,← hc]
  exact hT true L b hb e a.emb he _ (fun k => R.norm (e := e) (b := b k) (ha k))

variable {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)

def cold (T : ℝ) : Asymptotic Z.U :=
  Asymptotic.mk Z.U fun j => (R.experiment e T (Z.b j)).cold S (R.w T (Z.b j))

def warm {v : FinPlace K} {κ : ℝ} (_hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) : Asymptotic Z.U :=
  Asymptotic.mk Z.U fun j => (R.experiment e T (Z.b j)).bid S.arena (S.lab (Z.pr z j))
    (R.w T (Z.b j))

theorem cold_eq (hs : S.Valid) (v₀ : FinPlace K) (T : ℝ) :
    R.cold Z T = R.bill T (Z.coldLab v₀) (fun k => Z.b k) e S.arena :=
  mk_eq.mpr (Z.loss_cold hs v₀ (fun n => (R.experiment e T n).trial)
    (fun n => PowerPrice.extend _ (R.w T n) 0))

variable {v : FinPlace K} {κ : ℝ}

theorem point (hs : S.Valid) (v₀ v : FinPlace K) (hk : 0 < κ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (R.cold Z T - R.warm Z hk z T)
        (P.cost (Z.coldLab v₀) 0 - P.cost (Z.thermalLab hk z) 0 + P.dues κ v) ε := by
  filter_upwards [R.both (F := F) v₀ 0 (half_pos he),
    R.both (F := F) v κ (half_pos he)] with T hc hw
  intro z
  have c : Near (R.cold Z T - base P Z v₀ T)
      (P.cost (Z.coldLab v₀) 0) (ε/2) := by
    rw [R.cold_eq Z hs v₀]
    have hi := hc (Z.coldLab v₀) (fun k => Z.b k)
      ⟨1, one_pos, fun _ => (one_mul _).symm⟩ e S.arena rfl (fun k => S.generic_lab (Z.cold v₀ k))
    simp [Mux.dues] at hi
    exact hi
  have w : Near (R.warm Z hk z T - base P Z v₀ T)
      (P.cost (Z.thermalLab hk z) 0 - P.dues κ v) (ε/2) := by
    rw [bench P Z hs v₀ hk z]
    exact hw (Z.thermalLab hk z) (fun k => Z.b k)
      ⟨1, one_pos, fun _ => (one_mul _).symm⟩ e S.arena rfl (fun k => S.generic_lab (Z.pr z k))
  rw [sub_add]
  exact c.diff w

def loss (S : Gauss.System e) (v : FinPlace K) (κ T : ℝ) (b : ℕ) : ℝ :=
  S.mean v (κ / b) (S.loss (R.experiment e T b).trial
    (PowerPrice.extend _ (R.w T b) 0))

theorem transfer (hs : S.Valid) (v₀ : FinPlace K) (V : Finset (FinPlace K)) (hk : 0 < κ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ᶠ k in Z.U, ∀ v ∈ V,
      P.cost (Z.coldLab v₀) 0 - Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0) +
        P.dues κ v ≤ R.loss S v κ T (Z.b k) + ε := by
  have := Cone.costs
  have := bose
  have := profiles
  filter_upwards [V.eventually_all.mpr fun v _ => R.point Z hs v₀ v hk (half_pos he)]
    with T hT
  refine V.eventually_all.mpr fun v hv => ?_
  let g (z : Z.Z v κ) :=
    P.cost (Z.coldLab v₀) 0 - P.cost (Z.thermalLab hk z) 0 + P.dues κ v - ε/2
  have hb : Mean.Bdd g := by
    obtain ⟨M,h⟩ := (sensorFormula P).2 v κ 0
    exact (((Mean.Bdd.const _).sub ⟨M,fun _ => h _⟩).add (.const _)).sub (.const _)
  let f (j : Z.I) : S.Ω v (κ / Z.b j) → ℝ :=
    S.loss (R.experiment e T (Z.b j)).trial (PowerPrice.extend _ (R.w T (Z.b j)) 0)
  have ht (j) : 0 < κ / Z.b j := div_pos hk (Z.b_pos_real j)
  have hl (z : Z.Z v κ) : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in Z.U, g z ≤ f j (Z.pr z j) + δ := by
    have h : const Z.U (g z) ≤ R.cold Z T - R.warm Z hk z T := (hT v hv z).lower
    rw [cold,warm,← mk_const,← mk_sub] at h
    exact mk_le.mp h
  filter_upwards [Z.fatou f (fun j => hs.bdd _ _ _ (ht j)) (fun j => hs.nonneg _ _ (ht j))
    hb hl _ (half_pos he)] with k h
  change Z.mean v κ g ≤ R.loss S v κ T (Z.b k) + ε/2 at h
  simp only [g,Mean.add,Mean.sub,Mean.const] at h
  linarith only [h]

open PowerPrice
def routed (S : Gauss.System e) (T : ℝ) (n : ℕ) (i : D) (t : P.Term i) :=
  R.feed ((R.experiment e T n).route
    (vars (P.Assign n) S.arena (R.w T n))) i t

theorem marker_price (hs : S.Valid) (v : FinPlace K) (T : ℝ) (f : ℕ → D → ℕ → ℝ)
    (hf : ∀ n s, f n s 0 = 0) :
    (Asymptotic.mk Z.U fun j => S.coldPrice (R.experiment e T (Z.b j)).trial
      (extend _ (R.w T (Z.b j)) (f (Z.b j)))) =
    Asymptotic.mk Z.U fun j => (P.rig e 1 T true (Z.b j)).charge (S.lab (Z.cold v j)) S.arena.emb
      (R.routed S T (Z.b j)) (f (Z.b j)) := by
  refine (mk_eq.mpr (Z.loss_cold hs v (fun n => (R.experiment e T n).trial)
    (fun n => extend _ (R.w T n) (f n)))).trans ?_
  apply congrArg
  funext j
  rw [Wired.price_eq _ (S.generic_lab _) _ (hf _)]
  exact R.price _ _ _ _ _ _ _

def markerDrop (S : Gauss.System e) (T C ε : ℝ) (b : ℕ) :=
  (R.experiment e T b).drop S (R.w T b) (Hermite.fee C ε b)

theorem marker_bound (hs : S.Valid) (v : FinPlace K) :
    ∀ᶠ T in atTop, ∀ C ε : ℝ, 0 < ε →
      (Asymptotic.mk Z.U fun j => R.markerDrop S T C ε (Z.b j)) ≤ const Z.U (ε * markerFee P C) := by
  have := Cone.costs
  have := bose
  have := Degree.penaltyTheory
  filter_upwards [eventually_gt_atTop 0,P.eventually_floorScore_lt one_pos 0 0] with T ht hq
  intro C ε hε
  have hfee (n : ℕ) : Hermite.fee (I := D) C ε n = charges (fun _ => 1) C n ε := by
    funext s k
    simp only [Hermite.fee,charges,one_mul]
  change Asymptotic.mk Z.U (fun j => S.coldPrice (R.experiment e T (Z.b j)).trial
    (extend _ (R.w T (Z.b j)) 0) -
    S.coldPrice (R.experiment e T (Z.b j)).trial
    (extend _ (R.w T (Z.b j)) (Hermite.fee C ε (Z.b j)))) ≤ _
  simp_rw [hfee]
  rw [mk_sub, R.marker_price Z hs v T (fun _ => 0) (fun _ _ => rfl),
    R.marker_price Z hs v T (fun n => charges (fun _ => 1) C n ε) (fun _ _ => charges_zero ..)]
  refine uniform_marker_loss Z.U (Z.coldLab v).lab (fun j => Z.b j) Z.b_pos_real
    (Z.coldLab v).rate (fun j => P.rig e 1 T true (Z.b j)) P.sector
    (fun _ => P.rig_typed _ _ _ _ _) (fun _ => Mux.height_pos one_pos ht)
    (fun _ => rfl) (P.floorScore_pos one_pos ht) P.weight_pos
    (fun _ => mul_div_mul_left _ _ (Mux.height_pos one_pos ht).ne') S.arena.emb
    (fun j => R.routed S T (Z.b j)) ?_ C hε
  intro j i t
  change (S.lab (Z.cold v j)).av _ < _
  rw [routed,R.norm (S.generic_lab _),Real.exp_lt_exp,neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (hq i t) (Z.b_pos_real j)

end Routing
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.Routing.transfer
#print axioms Erdos137.Relative.Multiplex.Routing.marker_bound

end

/- One finite empirical comparison for a routing of arbitrary arity.
   Both the discounted ordinary paths and the marked paths contribute
   to the same averaged Hermite energy. There is no fictitious fee
   for the signal coordinate of an ordinary window. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Routing
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter Asymptotic NumberField
open scoped Classical BigOperators

variable {E X J D : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (U : Common E) {P : Mux E A J D N}
  (R : Routing P)

abbrev Sites (κ T C u : ℝ) (b : ℕ) :=
  letI : Fintype (P.Assign b) := Fintype.ofFinite _
  ∀ v : InfinitePlace E, PlaceData U.S
    (R.experiment (algebraMap E (AlgebraicClosure E)) T b)
    (R.w T b) C u (κ/b) (κ/u) b v

theorem penalty (V : Finset (FinPlace E)) {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ T in atTop, ∀ C u : ℝ, 0 < u → ∀ η : ℝ, 0 < η → ∀ᶠ k in U.Z.U,
      (mass V + 1 + κ/u) * R.markerDrop U.S T C u (U.Z.b k) ≤
        (κ + (mass V + 1)*u) * markerFee P C + η := by
  have := Cone.costs
  have := Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  have hs : U.S.Valid := Newton.valid_on_core U.core
  filter_upwards [R.marker_bound U.Z hs U.P.v₀] with T hT
  intro C u hu η hη
  have hm : 0 ≤ mass V := sum_nonneg fun v _ => v.place.weight_pos.le
  have hp : 0 < mass V + 1 + κ/u := by positivity
  have h := hT C u hu
  rw [← mk_const,mk_le] at h
  filter_upwards [h _ (div_pos hη hp)] with k hk'
  refine (mul_le_mul_of_nonneg_left hk' hp.le).trans_eq ?_
  rw [mul_add,mul_div_cancel₀ _ hp.ne',← mul_assoc,add_mul,div_mul_cancel₀ _ hu.ne',
    add_comm ((mass V + 1)*u)]

def rawCold (T : ℝ) (b : ℕ) :=
  (R.experiment (algebraMap E (AlgebraicClosure E)) T b).cold U.S (R.w T b)

theorem ice {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ᶠ k in U.Z.U,
      P.cost (U.Z.coldLab U.P.v₀) 0 ≤ rawCold U R T (U.Z.b k) - rawBase U P T k + ε := by
  have := Cone.costs
  have := Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  have hs : U.S.Valid := Newton.valid_on_core U.core
  filter_upwards [R.both (F := AlgebraicClosure E) U.P.v₀ 0
    (half_pos he)] with T hc
  have h : Near (R.cold U.Z T - base P U.Z U.P.v₀ T)
      (P.cost (U.Z.coldLab U.P.v₀) 0) (ε/2) := by
    rw [R.cold_eq U.Z hs U.P.v₀]
    have hi := hc (U.Z.coldLab U.P.v₀) (fun k => U.Z.b k)
      ⟨1, one_pos, fun _ => (one_mul _).symm⟩ (algebraMap E (AlgebraicClosure E)) U.S.arena
      rfl (fun k => U.S.generic_lab (U.Z.cold U.P.v₀ k))
    simp [Mux.dues] at hi
    exact hi
  have h' : const U.Z.U (P.cost (U.Z.coldLab U.P.v₀) 0 - ε/2) ≤
      Asymptotic.mk U.Z.U (fun k => rawCold U R T (U.Z.b k)) - Asymptotic.mk U.Z.U (rawBase U P T) := h.lower
  rw [← Asymptotic.mk_const,← Asymptotic.mk_sub,Asymptotic.mk_le] at h'
  filter_upwards [h' _ (half_pos he)] with k hk
  linarith only [hk]

def averageB {κ T C u : ℝ} {b : ℕ} (d : Sites U R κ T C u b) :=
  letI : Fintype (P.Assign b) := Fintype.ofFinite _
  𝔼 σ : E →+* ℂ, κ * (d (InfinitePlace.mk σ)).B

def deformed {κ T C u : ℝ} {b : ℕ} (d : Sites U R κ T C u b) :=
  letI : Fintype (P.Assign b) := Fintype.ofFinite _
  𝔼 σ : E →+* ℂ, (d (InfinitePlace.mk σ)).price (up (Mux.height 1 T))

theorem empirical [IsTotallyComplex E] (V : Finset (FinPlace E)) {κ u : ℝ} (hk : 0 < κ)
    (T C : ℝ) (hu : 0 < u) {b : ℕ} (hb : 0 < b) (d : Sites U R κ T C u b) :
    (∑ v ∈ V, v.place.weight * R.loss U.S v κ T b) ≤
      averageB U R d + remainder P κ b + (deformed U R d - rawCold U R T b) +
      (mass V + 1 + κ/u) * R.markerDrop U.S T C u b := by
  have := Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  let : Fintype (P.Assign b) := Fintype.ofFinite _
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have h := comparison U.core V (div_pos hk hb')
    (show κ / u * u = κ / b * b by
      rw [div_mul_cancel₀ _ hu.ne',div_mul_cancel₀ _ hb'.ne'])
    hu.le (div_pos hk hu).le hb (up (Mux.height 1 T)) (fun _ => rfl) d
  let W := R.experiment (algebraMap E (AlgebraicClosure E)) T b
  have eq (σ : E →+* ℂ) :
      κ / b * (b * (d (InfinitePlace.mk σ)).B + overhead D (P.Assign b) + W.trial.dim) =
        κ * (d (InfinitePlace.mk σ)).B + remainder P κ b := by
    rw [Wired.trial_dim,overhead,remainder]
    field_simp
    ring
  change _ ≤ (𝔼 σ : E →+* ℂ,
    (κ / b * (b * (d (InfinitePlace.mk σ)).B + overhead D (P.Assign b) + W.trial.dim)
    + ((d (InfinitePlace.mk σ)).price (up (Mux.height 1 T)) - rawCold U R T b))) + _ at h
  simp only [eq,expect_add_distrib,expect_sub_distrib,Fintype.expect_const] at h
  exact h

/-- The remaining local inequality. A correction computed from the
    radii appears with opposite signs in its two terms, so it can
    already be canceled here. -/
def Local (V : Finset (FinPlace E)) (κ B ε : ℝ) : Prop :=
  ∃ᶠ T in atTop, ∃ C u : ℝ, 0 < u ∧ ∃ᶠ k in U.Z.U,
    ∃ d : Sites U R κ T C u (U.Z.b k),
      deformed U R d - rawBase U P T k + averageB U R d +
        (κ + (mass V + 1)*u) * markerFee P C ≤
      P.cost (U.Z.coldLab U.P.v₀) (P.discount κ) + B + ε

theorem pf [IsTotallyComplex E] (V : Finset (FinPlace E)) {κ B : ℝ} (hk : 0 < κ)
    (h : ∀ ε : ℝ, 0 < ε → Local U R V κ B ε) :
    (∑ v ∈ V, v.place.weight * (P.cost (U.Z.coldLab U.P.v₀) 0 -
      U.Z.mean v κ (fun z => P.cost (U.Z.thermalLab hk z) 0) + P.dues κ v)) ≤
      P.cost (U.Z.coldLab U.P.v₀) (P.discount κ) - P.cost (U.Z.coldLab U.P.v₀) 0 + B := by
  have := Cone.costs
  have := Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  have hs : U.S.Valid := Newton.valid_on_core U.core
  apply le_of_forall_pos_le_add
  intro η hη
  have hm : 0 ≤ mass V := sum_nonneg fun v _ => v.place.weight_pos.le
  have hp : 0 < mass V + 4 := by positivity
  let ε := η/(mass V + 4)
  have he : 0 < ε := div_pos hη hp
  have localEst := h ε he
  unfold Local at localEst
  obtain ⟨T,⟨C,u,hu,ht⟩,hl,hd,hi⟩ := (localEst.and_eventually
    ((R.transfer U.Z hs U.P.v₀ V hk he).and ((penalty U R V hk).and (ice U R he)))).exists
  have hr := (vanishes U P κ).eventually (gt_mem_nhds he)
  obtain ⟨k,⟨d,hb⟩,hv,ha,hc,hk'⟩ := (ht.and_eventually
    (hl.and ((hd C u hu ε he).and (hi.and hr)))).exists
  have hf := sum_le_sum (s := V) fun v hV =>
    mul_le_mul_of_nonneg_left (hv v hV) v.place.weight_pos.le
  conv_rhs at hf => simp only [mul_add,sum_add_distrib,← sum_mul]
  have hx := empirical U R V hk T C hu (U.Z.b_pos k) d
  have hh : (mass V + 4) * ε = η := mul_div_cancel₀ _ hp.ne'
  unfold mass at hh hb hx ha
  linarith only [hf,hb,ha,hc,hk',hx,hh]

end Erdos137.Relative.Multiplex.Routing
#print axioms Erdos137.Relative.Multiplex.Routing.empirical
#print axioms Erdos137.Relative.Multiplex.Routing.pf

end

noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset NumberField
open scoped Classical BigOperators

variable {E X D : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Finite X] [Nonempty X]
  [Fintype D] [DecidableEq D] {A : Env X} (U : Common E) (P : Mux E A Unit D 1)
  {κ : ℝ} {hk : 0 < κ} {Y : Joint.Rows E A} {t : Test E A}

theorem routed_grid (g : Factor) (n : ℕ) (V : Finset (FinPlace E))
    (hp : t.Pure) (hm : Exact P (t + Y.test hk)) (hV : (Y.test hk).Covered V) (F : ℝ)
    (R : Routing (P.grid g n))
    (h : ∀ ε : ℝ, 0 < ε → R.Local U V κ
      ((∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * (F + Y.archDebt)) ε) :
    (∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
      Pool.gap U.Z U.P.v₀ (t + Y.test hk) V hk (P.factor g s)) ≤
      (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * F := by
  have hq := (R.pf U V hk h).trans (add_le_add (discount_grid U P hm.toMatch g n hk) le_rfl)
  have hf :
      (∑ v ∈ V, v.place.weight * (∑ s : Mux.WindowProtocol D n,
        (P.factor g s).val * U.localGap (t + Y.test hk) v hk (P.factor g s))) +
      (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * Y.archDebt ≤
        ∑ v ∈ V, v.place.weight * ((P.grid g n).cost (U.Z.coldLab U.P.v₀) 0 -
          U.Z.mean v κ (fun z => (P.grid g n).cost (U.Z.thermalLab hk z) 0) +
            (P.grid g n).dues κ v) := by
    rw [← Y.cancel hk hV,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    rw [mul_left_comm (∑ s : Mux.WindowProtocol D n, (P.factor g s).val),← mul_add,
      cold_grid U P hm.toMatch g n,warm_grid U P hm.toMatch g n v hk]
    simp only [Common.localGap,mul_sub,sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (debt_le P g n v hk t hp Y hm))
      v.place.weight_pos.le
  rw [U.gap_sum (t + Y.test hk) V hk (fun s : Mux.WindowProtocol D n => P.factor g s)]
  linear_combination hf + hq

theorem routed_target (f : ℕ → ℝ → ℝ) (G : Plan E A)
    (hp : G.rest.Pure) (hm : Exact P (G.test + Y.test hk))
    (h : ∀ V : Finset (FinPlace E), (G.test + Y.test hk).Covered V →
      ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ g : Factor, ∃ R : Routing (P.grid g n),
        ∀ ε : ℝ, 0 < ε → R.Local U V κ
          ((∑ s : Mux.WindowProtocol D n, (P.factor g s).val) *
            (G.budget κ f + κ * (Y.test hk).fee + δ + Y.archDebt)) ε) :
    Target U.P f G Y hk := by
  apply U.window _ hk
  intro V hV δ hδ
  obtain ⟨n,hn⟩ := h V hV δ hδ
  refine ⟨Mux.WindowProtocol D n,inferInstance,inferInstance,P.ratioProd,?_⟩
  intro g
  obtain ⟨R,hR⟩ := hn g
  exact routed_grid U P g n V (Joint.Rows.pure_group G hp) hm ((Test.all_add ..).mp hV).2 _ R hR

theorem split_target (f : ℕ → ℝ → ℝ) (G : Plan E A)
    (hp : G.rest.Pure) (hm : Exact P (G.test + Y.test hk))
    (h : ∀ V : Finset (FinPlace E), (G.test + Y.test hk).Covered V →
      ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ g : Factor, ∀ ε : ℝ, 0 < ε →
        (split (P.grid g n)).Local U V κ
          ((∑ s : Mux.WindowProtocol D n, (P.factor g s).val) *
            (G.budget κ f + κ * (Y.test hk).fee + δ + Y.archDebt)) ε) :
    Target U.P f G Y hk := by
  apply routed_target U P f G hp hm
  intro V hV δ hδ
  obtain ⟨n,hn⟩ := h V hV δ hδ
  exact ⟨n,fun g => ⟨split _,hn g⟩⟩

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.routed_grid
#print axioms Erdos137.Relative.Multiplex.routed_target
#print axioms Erdos137.Relative.Multiplex.split_target

end

/- A.3 uses a zero-temperature simulation. For fields containing
   sqrt(3), all the approximations needed for the polynomial input
   can be made with globally integral coefficients at the chosen
   complex embedding, so the ordinary Gauss trial suffices.
   The power-leg calculation follows OpenAI math d8a83e95
   (Apache 2.0), OAI/NumberTheory/Beal/Bose/Universality.lean. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone NumberField Finset Filter Asymptotic Newton MvPolynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

theorem global_dense [IsTotallyComplex K] {r : K} (hr : r^2 = 3) (φ : K →+* ℂ) :
    DenseRange (φ.comp (algebraMap (𝓞 K) K)) := by
  obtain ⟨b,hb⟩ : ∃ b : 𝓞 K, (φ b).im ≠ 0 := by
    by_contra! h
    apply IsTotallyComplex.complexEmbedding_not_isReal φ
    apply ComplexEmbedding.isReal_iff.mpr
    apply IsFractionRing.ringHom_ext (A := 𝓞 K)
    intro x
    change (starRingEnd ℂ) (φ (x:K)) = φ (x:K)
    apply Complex.ext <;> simp [h]
  let a : 𝓞 K := ⟨r,IsIntegral.of_pow (n:=2) (by decide) (by
    rw [hr]
    simpa using (isIntegral_natCast (B:=K) (R:=ℤ) 3))⟩
  let u := Real.sqrt 3
  have hu : u^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < u := Real.sqrt_pos.2 (by norm_num)
  have he : φ r = u ∨ φ r = -(u:ℂ) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,hr,map_ofNat,← Complex.ofReal_pow,hu]
    norm_num
  have hk : 0 < 2-u := by nlinarith
  have hl : 2-u < 1 := by nlinarith
  rcases he with h|h
  · apply local_dense (s := 2-a) (u := 2-u) _ hk hl (b := b) hb
    simp only [RingHom.comp_apply,map_sub,map_ofNat,Complex.ofReal_sub,Complex.ofReal_ofNat]
    exact congrArg ((2:ℂ) - ·) h
  · apply local_dense (s := 2+a) (u := 2-u) _ hk hl (b := b) hb
    simp only [RingHom.comp_apply,map_add,map_ofNat,Complex.ofReal_sub,Complex.ofReal_ofNat]
    change 2 + φ r = 2 - (u:ℂ)
    rw [h,sub_eq_add_neg]

variable {A B ν I X : Type} [Field A] [Field B] [Fintype I] [Finite ν] [Finite X]
    [Nonempty X] {j : K →+* A}

omit [Finite X] [Nonempty X] in
theorem high_generic {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
    {w : ν → ℝ} {P : MvPolynomial ν A}
    (h : High w 0 P) (hi : P ∈ intPoly ν A) :
    p.av (a.eval w P) ≤ 1 := by
  rw [Arena.eval,expand (P := P) (D := P.support) Subset.rfl]
  refine ultra_sum _ _ zero_le_one fun d _ => ?_
  rw [map_mul,mon_radius (w := -w) (ha.av_x w),map_neg]
  refine (mul_le_of_le_one_left (p.av.nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h d.val d.property)))).trans ?_
  exact abv_le_one_of_isIntegral p.ultra ((intPoly_coeff hi d.val).map a.emb.toIntAlgHom)

structure ColdProbe (A ν I X : Type) [Field A] where
  env : Env X
  tap : View Plane X
  sep : ∀ x y, (∀ s, tap.rel s x y) → x = y
  H : Plane
  P : I → X → MvPolynomial ν A
  w : ν → ℝ
  high : ∀ i x, High w 0 (P i x)
  integral : ∀ i x, P i x ∈ intPoly ν A

namespace ColdProbe
variable (M : ColdProbe A ν I X)

def trial : Trial A ν X where
  env := M.env
  tap := M.tap
  S := I
  idx _ := Fin (Nat.card X)
  site _ := M.H
  coeff i k x := M.P i x ^ k.val
  unit _ := ⟨⟨0,Nat.card_pos⟩,fun _ => pow_zero _⟩
  integral i k x := pow_mem (M.integral i x) k.val
  sep := M.sep

def value (a : Arena A B) (i : I) (x : X) := a.eval M.w (M.P i x)
def price (a : Arena A B) (p : PriceAt B) :=
  (Body.view p.lab M.tap + (∑ i, Leg.power p.lab (M.value a i)).atSite M.H).cost M.env

theorem price_eq {a : Arena A B} {p : PriceAt B} (ha : a.Generic p) :
    M.price a p = M.trial.price a p M.w := by
  have leg (i : I) : M.trial.leg a p M.w i = Leg.power p.lab (M.value a i) := by
    refine (M.trial.gen_leg ..).unique ?_
    have ev : (fun k x => a.eval M.w (M.trial.coeff i k x)) =
        (fun k : Fin (Nat.card X) => M.value a i ^ k.val) := by
      funext k x
      simp [trial,value]
    rw [ev]
    exact Leg.gen_power_card (fun x => high_generic ha (M.high i x) (M.integral i x))
  unfold price Trial.price Trial.body
  have hsum (s : Finset I) :
      (∑ i ∈ s, Leg.power p.lab (M.value a i)).atSite M.H =
      ∑ i ∈ s, (M.trial.leg a p M.w i).atSite M.H := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,Leg.atSite_add,ih,leg]
  rw [hsum]
  rfl

variable {S : Gauss.System j} (Z : Gauss.Zoom S)

theorem simulate (hs : S.Valid) (v : FinPlace K)
    {ν I X : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Finite (ν n)]
    [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (Q : ∀ n, ColdProbe A (ν n) (I n) (X n)) :
    (Asymptotic.mk Z.U fun k => (Q (Z.b k)).price S.arena S.cold) =
    Asymptotic.mk Z.U fun k => (Q (Z.b k)).price S.arena (S.lab (Z.cold v k)) := by
  simp_rw [price_eq _ S.generic_cold,price_eq _ (S.generic_lab _)]
  exact mk_eq.mpr (Z.loss_cold hs v (fun n => (Q n).trial) (fun n => (Q n).w))

end ColdProbe
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.global_dense
#print axioms Erdos137.Relative.Hermite.ColdProbe.simulate

end

/- A single routing, with an integral polynomial presentation of
   the transformed power legs. The ordinary sensors and the marked
   blocks share the same zero-temperature comparison. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Routing
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter Asymptotic NumberField
open scoped Classical BigOperators
variable {E X J D : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (U : Common E) {P : Mux E A J D N}
  (R : Routing P)

abbrev Vars (b : ℕ) := Option (PowerPrice.Var (P.Assign b) R.ι)

abbrev Input (b : ℕ) :=
  ColdProbe (AlgebraicClosure E) (R.Vars b) D (P.Assign b)

def edge {b : ℕ} (w : R.Vars b → ℝ) (i : D) (j : R.ι i) :=
  w (some (.inl ⟨i,j⟩))

/-- The polynomial presentation must be the one used before the
    Hermite matrix. Paths may have extra empty slots. Only the sum
    over an occupied prefix is prescribed. -/
def Matches {κ T C u : ℝ} {b : ℕ} (d : Sites U R κ T C u b)
    (Q : InfinitePlace E → R.Input b)
    (ρ : InfinitePlace E → D → Fin (N+1) → ℝ) : Prop :=
  letI : Fintype (P.Assign b) := Fintype.ofFinite _
  ∀ v, (Q v).env = P.rigEnv b ∧
    (Q v).tap = (P.rigTap 1 T true b).view ∧ (Q v).H = up (Mux.height 1 T) ∧
    (Q v).w = (d v).w₁ ∧ (Q v).value U.S.arena = (d v).f ∧
    ∀ i t, ∑ j ∈ R.path i (R.slot i t), R.edge (d v).radius i j =
      (∑ k ∈ Iic t.1, ρ v i k) + if t.2.isSome then 0 else (P.win i).tau

theorem matched_price {κ T C u : ℝ} {b : ℕ} {d : Sites U R κ T C u b}
    {Q : InfinitePlace E → R.Input b} {ρ : InfinitePlace E → D → Fin (N+1) → ℝ}
    (h : Matches U R d Q ρ) :
    deformed U R d = 𝔼 σ : E →+* ℂ, (Q (InfinitePlace.mk σ)).price U.S.arena U.S.cold := by
  let : Fintype (P.Assign b) := Fintype.ofFinite _
  apply expect_congr rfl
  intro σ _
  obtain ⟨he,ht,hH,_,hf,_⟩ := h (InfinitePlace.mk σ)
  unfold ColdProbe.price
  rw [he,ht,hH,hf]
  rfl

def radialCost (P : Mux E A J D N) (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) :=
  ∑ i, ∑ j, -(κ * ((P.sector i).mass / (bandAt (P.base i) j.val).lo)) * ρ i j

omit [Finite X] [Nonempty X] [Fintype J] [Fintype D] in
theorem weighted_increment (b : Band) (f : Fin (N+1) → ℝ) :
    (∑ j, prob b j * f j) = ∑ j, ratio b ^ j.val * increment f j := by
  let g (j : Fin (N+1)) := ratio b ^ j.val * f j
  suffices (∑ j, (g j - prob b j * f j)) =
      ∑ j, (g j - ratio b ^ j.val * increment f j) by
    simpa only [sum_sub_distrib,sub_right_inj] using this
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun j => g j - ratio b ^ j.val * increment f j)]
  simp only [g,prob,ite_true,Fin.castSucc_ne_last,ite_false,Fin.val_succ,Fin.val_castSucc,
    increment,Fin.cases_zero,Fin.cases_succ,mul_one,sub_self,zero_add,add_zero]
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

def cumulative (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (i : D) (j : Fin (N+1)) :=
  ∑ k ∈ Iic j, κ * ρ i k

omit [Fintype D] in
theorem inc_cumulative (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) (i : D) (j : Fin (N+1)) :
    increment (cumulative κ ρ i) j = κ * ρ i j := by
  cases j using Fin.cases with
  | zero =>
    have h : Iic (0 : Fin (N+1)) = {0} := by ext k; simp
    simp [increment,cumulative,h]
  | succ j =>
    have hp : Iic j.succ = insert j.succ (Iic j.castSucc) := by
      ext k
      simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      omega
    have hn : j.succ ∉ Iic j.castSucc := by simp [Fin.le_def]
    simp [increment,cumulative,hp,sum_insert hn]

omit [Finite X] [Nonempty X] [Fintype J] in
theorem correction_eq (v : FinPlace E) (κ : ℝ) (ρ : D → Fin (N+1) → ℝ) :
    P.correction v 0 (cumulative κ ρ) = -radialCost P κ ρ := by
  unfold Mux.correction radialCost
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [Win.slope_zero,add_zero,weighted_increment,Finset.mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [inc_cumulative,bandAt_lo,div_div_eq_mul_div]
  unfold Mux.weight Mux.sector
  ring

def labPrice (Q : ∀ b : ℕ, InfinitePlace E → R.Input b) (v : InfinitePlace E) :=
  Asymptotic.mk U.Z.U fun k => (Q (U.Z.b k) v).price U.S.arena (U.S.lab (U.Z.cold U.P.v₀ k))

theorem compare (Q : ∀ b : ℕ, InfinitePlace E → R.Input b) (v : InfinitePlace E)
    (T c : ℝ)
    (h : labPrice U R Q v - base P U.Z U.P.v₀ T ≤ const U.Z.U c) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U.Z.U,
       (Q (U.Z.b k) v).price U.S.arena U.S.cold - rawBase U P T k ≤ c + ε := by
  have := Cone.costs
  have := Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  have hs : U.S.Valid := Newton.valid_on_core U.core
  have he : (Asymptotic.mk U.Z.U fun k => (Q (U.Z.b k) v).price U.S.arena U.S.cold) =
      labPrice U R Q v := ColdProbe.simulate U.Z hs U.P.v₀ (fun b => Q b v)
  rw [← he,show base P U.Z U.P.v₀ T = Asymptotic.mk U.Z.U (rawBase U P T) from rfl,
    ← mk_sub,← mk_const] at h
  exact mk_le.mp h

def Concrete (V : Finset (FinPlace E)) (κ B ε : ℝ) : Prop :=
  ∃ᶠ T in atTop, ∃ C u : ℝ, 0 < u ∧
    ∃ (Q : ∀ b : ℕ, InfinitePlace E → R.Input b)
      (ρ : InfinitePlace E → D → Fin (N+1) → ℝ),
    (∀ v, labPrice U R Q v - base P U.Z U.P.v₀ T ≤
      const U.Z.U (P.cost (U.Z.coldLab U.P.v₀) (P.discount κ) + radialCost P κ (ρ v) + ε/4)) ∧
    ∃ᶠ k in U.Z.U, ∃ d : Sites U R κ T C u (U.Z.b k),
      Matches U R d (Q (U.Z.b k)) ρ ∧
      averageB U R d + (κ + (mass V + 1)*u) * markerFee P C +
        (𝔼 σ : E →+* ℂ, radialCost P κ (ρ (InfinitePlace.mk σ))) ≤ B + ε/2

theorem local_of_concrete {V : Finset (FinPlace E)} {κ B ε : ℝ} (he : 0 < ε)
    (h : Concrete U R V κ B ε) : Local U R V κ B ε := by
  unfold Concrete at h
  unfold Local
  refine h.mono ?_
  rintro T ⟨C,u,hu,Q,ρ,hp,hq⟩
  refine ⟨C,u,hu,?_⟩
  have hv := eventually_all.mpr (fun σ : E →+* ℂ =>
    compare U R Q (InfinitePlace.mk σ) T _ (hp _) (ε/4) (by positivity))
  refine (hq.and_eventually hv).mono ?_
  rintro k ⟨⟨d,hd,hb⟩,hk⟩
  refine ⟨d,?_⟩
  have ha := expect_le_expect (s := univ) fun σ _ => hk σ
  simp only [expect_add_distrib,expect_sub_distrib,Fintype.expect_const] at ha
  rw [matched_price U R hd]
  linarith only [ha,hb]

end Erdos137.Relative.Multiplex.Routing
#print axioms Erdos137.Relative.Multiplex.Routing.matched_price
#print axioms Erdos137.Relative.Multiplex.Routing.local_of_concrete

end

/- Upper bracket for an arbitrary family of transformed power legs.
   No recovery of the original signals or lower bracket is needed.
   Adapted from OpenAI math d8a83e95 (Apache 2.0)
   OAI/NumberTheory/Beal/Sensor/{Send,Account,FormulaLimit}.lean. -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor OAI.NumberTheory.Transcendence.Arith MeasureTheory Profile Asymptotic Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}

namespace Schedule

variable {v : FinPlace K} {κ : ℝ} (S : Schedule P v κ)

def joint_path (i : D) (a : P.Piece i) : Trajectory N where
  B := P.base i
  h := S.h
  pos := S.pos
  off := if a.val = (P.win i).cut.J then P.start i else N
  large := by split; exact (P.start_gt i).le; exact le_rfl
  top j := if a.val = (P.win i).cut.J then Fin.lastCases 0 (P.top i) j else 0
  last := by simp

omit [NumberField K] in
theorem joint_path_curve (T : ℝ) (g : Fin (N+1) → ℝ) (i : D) (a : P.Piece i) :
    P.curve S.h T g i a = (S.joint_path i a).curve g T := by
  unfold Mux.curve Trajectory.curve
  congr 1
  funext j
  dsimp only [level, joint_path]
  split; rfl; rw [add_zero]

omit [NumberField K] in
theorem joint_off_core (i : D) : (S.joint_path i (P.core i)).off = P.start i := by
  simp [joint_path, core]

theorem joint_sent_core (T : ℝ) (lower : Bool) (i : D) (j : Fin N) :
    S.depth T lower i j =
      (S.joint_path i (P.core i)).sent (S.γ i) (S.η i) lower j T := by
  rw [Trajectory.sent, joint_off_core, depth, curve, joint_path_curve]
  rfl

theorem joint_target_core (i : D) (j : Fin N) :
    S.target i j =
      (S.joint_path i (P.core i)).target (S.γ i) (S.η i) j := by
  have he : S.γ i j.castSucc - S.η i j = S.δ i + (P.win i).slope v κ := by
    unfold γ η
    ring
  rw [Trajectory.target, he, target]
  simp [joint_path, band, core]

theorem joint_eventually_ok [Finite D] : ∀ᶠ T in atTop, S.OK T := by
  have hcurve (f : D → Fin (N+1) → ℝ) :
      ∀ᶠ T in atTop, ∀ i a, (P.curve S.h T (f i) i a).Valid := by
    simp_rw [S.joint_path_curve]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ => Trajectory.eventually_curve ..
  have hport : ∀ᶠ T in atTop, ∀ i, (S.port T i).Valid :=
    eventually_all.mpr fun i =>
      Trajectory.eventually_port _ (S.joint_off_core i).le (S.η i)
  have hw : ∀ᶠ T in atTop, ∀ l i j, Window 0 (S.depth T l i j) := by
    simp_rw [joint_sent_core]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => Trajectory.eventually_window ..
  have he : ∀ᶠ T in atTop, ∀ i j a, a ≠ P.core i → ∀ r, 0 < r →
      (S.curve T i a).cap r ≤ (S.port T i).line j r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun a => eventually_all.mpr fun ha => ?_
    have ho : (S.joint_path i a).off < P.start i := by
      have hne : a.val ≠ (P.win i).cut.J := fun h => ha (Subtype.ext h)
      simpa [joint_path, hne] using P.start_gt i
    simp_rw [curve, S.joint_path_curve]
    exact Trajectory.eventually_exterior _ (S.γ i) (S.η i) j ho
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt S.pos S.δ S.β,
    hcurve S.γ, hcurve 0, hport, hw, he]
    with T ht hs hc hn hp hw he
  exact ⟨ht, hs, hc, hn, hp, hw, fun i j _ => he i j _⟩

theorem joint_tends_slotErr (lower : Bool) (i : D) (j : Fin N) :
    Tendsto (fun T => S.slotErr T lower i j) atTop (𝓝 0) := by
  unfold slotErr
  simp_rw [joint_sent_core, joint_target_core]
  simpa only [mul_zero] using
    (Trajectory.tends_sent ..).const_mul (P.win i).cut.J.mass

private theorem joint_tends_sum_zero {ι : Type} [Fintype ι] (f : ℝ → ι → ℝ)
    (h : ∀ j, Tendsto (fun T => f T j) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ j, f T j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ (fun j _ => h j)

theorem joint_tends_error [Fintype D] [Fintype J] (lower : Bool) :
    Tendsto (fun T => S.error T lower) atTop (𝓝 0) :=
  joint_tends_sum_zero _ fun _ => joint_tends_sum_zero _ fun _ => joint_tends_sum_zero _ (S.joint_tends_slotErr lower _)

variable [Fintype D]

/-- Exact residual reduction, across sensors and pieces. -/
def joint_adjustment (T : ℝ) : ℝ :=
  ∑ i, ∑ a : P.Piece i, a.val.mass *
    ∫ r, (S.joint_path i a).reduction (S.γ i) T r ∂logHaar

theorem joint_tends_adjustment :
    Tendsto S.joint_adjustment atTop (𝓝 (P.correction v κ S.β)) := by
  unfold joint_adjustment correction
  refine tendsto_finsetSum _ fun i _ => ?_
  have hg : (∑ j, prob (P.base i) j * S.β i j) + (P.win i).slope v κ =
      ∑ j, prob (P.base i) j * S.γ i j := by
    simp only [γ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob, one_mul]
  have hm : (P.win i).cut.I.mass = ∑ a : P.Piece i, a.val.mass := by
    rw [(P.win i).cut.partition_parts.mass]
    exact (Finset.sum_attach _ _).symm
  rw [weight, div_mul_eq_mul_div, mul_div_assoc, hm, hg, Finset.sum_mul]
  exact tendsto_finsetSum _ fun a _ =>
    ((S.joint_path i a).tends_reduction (S.γ i)).const_mul a.val.mass

variable {S} [Bose] {T : ℝ} {L : ScaledModel v κ}

omit [Fintype D] in
theorem OK.joint_zoom_reduction (ho : S.OK T) (L : ScaledModel v κ) (i : D) (a : P.Piece i) :
    Tendsto (fun k =>
      (∫ r, (P.curve S.h T 0 i a).resid r ∂((L.lab k).μ a.val (L.b k))) -
      (∫ r, (S.curve T i a).resid r ∂((L.lab k).μ a.val (L.b k))))
      L.u (𝓝 (a.val.mass * ∫ r, (S.joint_path i a).reduction (S.γ i) T r ∂logHaar)) := by
  have hi : Integrable ((S.joint_path i a).reduction (S.γ i) T) logHaar := by
    apply Trajectory.integrable_reduction
    · rw [← joint_path_curve]
      exact ho.nominal i a
    · rw [← joint_path_curve]
      exact ho.curve i a
  refine (Bose.tends_μ L.lab a.val L.tendsto_b hi).congr (fun k => ?_)
  rw [← integral_sub (integral_ready _ _ _ (ho.nominal i a).radial_resid)
    (integral_ready _ _ _ (ho.curve i a).radial_resid)]
  simp_rw [Schedule.curve, S.joint_path_curve]
  rfl

variable [Fintype J]

theorem Run.joint_adjustment_eq (R : S.Run T L) :
    P.baseline S.h T L R.b - R.backing = const L.u (S.joint_adjustment T) := by
  unfold baseline backing baseCost
  rw [← mk_sub, mk_eq_const]
  simp only [raiseBy, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact tendsto_finsetSum _ (fun _ _ =>
    tendsto_finsetSum _ (fun _ _ => R.ok.joint_zoom_reduction ..))
end Schedule
end OAI.NumberTheory.Beal.WindowPrice.Mux
end

noncomputable section
namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  (R : S.Run T L)

def cap : Read L.series R.env :=
  (R.pages false).prod R.noiseBase

abbrev Signal := D → ∀ k : L.I, P.Assign (R.b k) → L.B

def powers (y : Signal R) (k : L.ι) :=
  (∑ i, Leg.power (L.series.lab k) (y i k.1)).atSite (up (Mux.height S.h T))

def value (y : Signal R) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k =>
    (Body.view (L.lab k).toPriceAt.lab (R.hardware k).tap +
       (∑ i, Leg.power (L.lab k).toPriceAt.lab (y i k)).atSite
         (up (Mux.height S.h T))).cost (R.hardware k).env

def Paid (y : Signal R) (ε : ℝ) : Prop :=
  ∃ M : Read L.series R.env, M.Realizes (powers R y) ∧
    M.UB (cap R) (R.excess + const L.U ε)

def excess (_R : S.Run T L) (i : D) := ∑ a : P.Piece i, toll L a.val (S.curve T i a).resid

def Packet (y : Signal R) {I : Type} [Fintype I] (f : I → D) (ε : ℝ) : Prop :=
  ∃ M : Read L.series R.env, M.Realizes (fun k =>
    (∑ i, Leg.power (L.series.lab k) (y (f i) k.1)).atSite (up (Mux.height S.h T))) ∧
    M.UB (cap R) ((∑ i, excess R (f i)) + const L.U ε)

private theorem same_site {I : Type} [Fintype I] {D : PriceModel} {Y : Type} [Finite Y]
    (M : I → Leg D Y) (H : Plane) :
    (∑ i, M i).atSite H = ∑ i, (M i).atSite H := by
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, Leg.atSite_add, ih]

variable [Profiles] [Bose]

omit [Profiles] [Bose] in
theorem collect {y : Signal R} {G : Type} [Fintype G] {I : G → Type} [∀ g, Fintype (I g)]
    (f : (Σ g, I g) ≃ D) (e : G → ℝ) {ε : ℝ} (he : ∑ g, e g ≤ ε)
    (h : ∀ g, Packet R y (fun i : I g => f ⟨g,i⟩) (e g)) : Paid R y ε := by
  unfold Packet at h
  choose M hm hu using h
  refine ⟨univ.sup M, ?_, ?_⟩
  · refine (Read.realizes_finset_sup (d := univ) (fun g _ => hm g)).congr ?_
    refine .of_forall fun k => ?_
    unfold powers
    rw [← Equiv.sum_comp f (fun i => Leg.power (L.series.lab k) (y i k.1)),
      Fintype.sum_sigma,same_site]
  · have hp := Read.ub_finset_sup (d := univ) (fun g _ => hu g)
    refine (hp.mono le_rfl (Finset.sup_le fun _ _ => le_rfl)).weaken ?_
    rw [sum_add_distrib,← map_sum]
    have hs := f.sum_comp (excess R)
    rw [Fintype.sum_sigma] at hs
    exact add_le_add hs.le (const_le.mpr he)

theorem ordinary {y : Signal R} (i : D) (h : ∀ᶠ k : L.ι in L.U, y i k.1 = R.sensed i k.1) :
    Packet R y (fun _ : Unit => i) 0 := by
  refine ⟨R.send i (R.full i), ?_, ?_⟩
  · simp only [Fintype.sum_unique]
    refine (R.realizes_send i).congr ?_
    filter_upwards [h] with k hk
    rw [hk]
    rfl
  · simp only [Fintype.sum_unique,map_zero,add_zero]
    suffices (R.send i (R.full i)).UB (R.send i (R.cap i)) (excess R i) from
      this.mono le_rfl (le_trans (b := R.transcript R.cap)
        (le_sup_of_le_right (Finset.le_sup (f := fun i => R.send i (R.cap i)) (mem_univ i)))
        R.cap_upper)
    refine Read.ub_finset_sup fun a _ => ?_
    exact (Probe.read_ub (R.mix_typed i) _ _).weaken
      (toll_resid L (Mux.Schedule.Run.focus P i a) (R.ok.curve i a)).le

open Erdos137.Relative.Cascade in
omit [Profiles] in
theorem cascade [L.WindowLaws] {y : Signal R} {I : Type} [Fintype I] (f : I → D)
    {n : ℕ} {B u ε : ℝ} (c : Sector)
    (z : I → Column (n+1) 0 u B) (x : I → ℕ → signal L R.Data)
    (hx : ∀ j, j ≤ n → typed R.env (.full c) (fun i => x i j))
    (htail : layer R.env (.full c) 0 (fun i => (z i).G n) (fun i => x i n) ≤ cap R)
    (step : ∀ j, j < n → Edge (cap R) (.full c) 0 (fun i => (z i).F (j+1))
      (fun i => (z i).G (j+1)) (fun i => (z i).G j)
      (fun i => x i (j+1)) (fun i => x i j))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ B)
    (hp : ∀ i, 0 < (z i).d 0 + (z i).δ 0)
    (h : ∀ i, (z i).H * (z i).r₀ ≤ (z i).d 0 + (z i).δ 0)
    (hh : ∀ i, (z i).H = Mux.height S.h T)
    (w : I → ∀ j, R.Data j → L.B) (g : I → L.I → L.B)
    (hg : ∀ i, ∀ᶠ k in L.u, (L.lab k).av (g i k) =
      Real.exp (-(((z i).d 0 + (z i).δ 0) / L.b k)))
    (hw : ∀ i, ∀ᶠ j in L.U, (R.env j).Typed c (w i j) ∧
      ∀ r, w i j r ∈ (L.lab j.1).S j.2 ∧ L.red j (w i j r) = x i 0 j r)
    (hy : ∀ i, ∀ᶠ j in L.U, (fun r => g i j.1 * w i j r) = y (f i) j.1)
    (ht : ∀ i, toll L c (z i).base ≤ excess R (f i))
    (he : ∑ i, (4*((n+1 : ℕ):ℝ)*B*u -
      c.mass * (∑ j ∈ range (n+1), (z i).δ j / (z i).l j)) ≤ ε) :
    Packet R y f ε := by
  have hl := realizes_layer z hp h hh (hx 0 (by omega)) w g hg hw
  refine ⟨_,hl.congr ?_,(Cascade.path (cap R) (.full c) z x hx htail step hu hu' hb).weaken ?_⟩
  · filter_upwards [eventually_all.mpr hy] with j hj
    simp_rw [hj]
  · rw [sum_add_distrib,← map_sum]
    exact add_le_add (sum_le_sum (fun i _ => ht i)) (const_le.mpr he)

variable [Costs]

omit [Costs] [Bose] in
theorem upper {y : Signal R} {ε : ℝ} (h : Paid R y ε) :
    outer L.u (LocalModel.U L.B) (value R y) ≤
      (R.pages false).cost + R.noiseBase.cost + (R.excess + const L.U ε) := by
  obtain ⟨M,hm,hu⟩ := h
  have he : (R.base ⊔ M).cost = outer L.u (LocalModel.U L.B) (value R y) := by
    rw [(R.realizes_base.sup hm).cost,value,outer_mk]
    congr 1
    funext k
    rw [← add_assoc,add_comm (Body.tap ..),PowerPrice.Rig.absorb_tap]
    rfl
  rw [← he,← Read.prod_cost]
  have hb : R.base ≤ cap R := (le_trans (b := R.transcript R.cap) le_sup_left R.cap_upper)
  exact ((hu.sup_left R.base).mono le_rfl (sup_le hb le_rfl)).cost

omit [Finite X] [Nonempty X] [Profiles] [Costs] [Bose] in
theorem ready (S : Mux.Schedule P v κ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, S.OK T ∧ S.error T false ≤ ε ∧
      P.correction v κ S.β - S.joint_adjustment T ≤ ε := by
  filter_upwards [S.joint_eventually_ok, (S.joint_tends_error false).eventually (ge_mem_nhds he),
    Metric.tendsto_nhds.mp S.joint_tends_adjustment _ he] with T ho hb ha
  rw [Real.dist_eq,abs_sub_comm] at ha
  exact ⟨ho,hb,(le_abs_self _).trans ha.le⟩

omit [Bose] in
theorem upper_net {y : Signal R} {ε : ℝ} (h : Paid R y ε) :
    value R y - R.backing - const L.u R.protocol ≤ const L.u (S.error T false + ε) := by
  rw [← outer_le (v := LocalModel.U L.B),map_sub,map_sub,
    outer_const,outer_const,R.outer_backing]
  refine le_trans (sub_le_sub (sub_le_sub (upper R h) le_rfl) le_rfl) ?_
  rw [map_add]
  exact le_trans (le_of_eq (show _ =
      ((R.pages false).cost - R.pageBill - const L.U R.protocol) + const L.U ε by abel))
    (add_le_add (abs_le.mp (R.pages_cost false)).2 le_rfl)

theorem paid_bound {y : Signal R} {ε : ℝ} (h : Paid R y ε)
    (he : S.error T false ≤ ε) (ha : P.correction v κ S.β - S.joint_adjustment T ≤ ε) :
    value R y - P.baseline S.h T L R.b ≤
      const L.u (R.protocol - P.correction v κ S.β + 3*ε) := by
  have h₁ := upper_net R h
  have h₂ : S.error T false + ε + R.protocol - S.joint_adjustment T ≤
      R.protocol - P.correction v κ S.β + 3*ε := by linarith
  refine le_trans ?_ (const_le.mpr h₂)
  rw [sub_eq_iff_eq_add.mp R.joint_adjustment_eq,map_sub,map_add (const L.u) (_ + ε)]
  exact le_trans (le_of_eq (show _ =
      value R y - R.backing - const L.u R.protocol + const L.u R.protocol -
      const L.u (S.joint_adjustment T) by abel))
    (sub_le_sub (add_le_add h₁ le_rfl) le_rfl)

end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.ready
#print axioms Erdos137.Relative.Multiplex.Bracket.paid_bound

end

/- Use the same shifted radii for a polynomial deformation, the ordinary
   signal readings, and the upper bracket for the transformed blocks. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Routing
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter Asymptotic NumberField
open scoped Classical BigOperators

variable {E X J D : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (U : Common E) {P : Mux E A J D N}
  (R : Routing P)

abbrev Radii (_P : Mux E A J D N) := D → Fin (N+1) → ℝ

def schedule (P : Mux E A J D N) (κ : ℝ) (ρ : Radii P) :
    Mux.Schedule P U.P.v₀ 0 := ⟨1,one_pos,P.discount κ,cumulative κ ρ⟩

def Suitable (κ T : ℝ) (ρ : Radii P) {b : ℕ} (Q : R.Input b) : Prop :=
  Q.env = P.rigEnv b ∧ Q.tap = (P.rigTap 1 T true b).view ∧
  Q.H = up (Mux.height 1 T) ∧
  ∀ i t, ∑ j ∈ R.path i (R.slot i t), R.edge Q.w i j =
    P.score 1 T (P.discount κ) (cumulative κ ρ) i t / b

omit [Nonempty X] in
theorem shifted {κ T C u : ℝ} {b : ℕ} (d : Sites U R κ T C u b)
    (v : InfinitePlace E) (i : D) (j : R.ι i) :
    letI : Fintype (P.Assign b) := Fintype.ofFinite _
    R.edge (d v).w₁ i j = R.w T b i j + κ/b * R.edge (d v).radius i j := by
  let : Fintype (P.Assign b) := Fintype.ofFinite _
  have h := congrFun (d v).shift (some (.inl ⟨i,j⟩))
  change κ / b * R.edge (d v).radius i j =
    R.edge (d v).w₁ i j - R.w T b i j + (κ/u) * (R.w T b i j - R.w T b i j) at h
  linarith only [h]

omit [Nonempty X] in
/-- The reserved signal weight is exactly the window's tau. -/
theorem suitable_shift {κ T C u : ℝ} {b : ℕ} (d : Sites U R κ T C u b)
    {Q : InfinitePlace E → R.Input b} {ρ : InfinitePlace E → Radii P}
    (hm : Matches U R d Q ρ) (v : InfinitePlace E) :
    Suitable R κ T (ρ v) (Q v) := by
  let : Fintype (P.Assign b) := Fintype.ofFinite _
  obtain ⟨he,ht,hH,hw,_,hr⟩ := hm v
  refine ⟨he,ht,hH,?_⟩
  intro i t
  rw [hw]
  simp_rw [shifted U R d v]
  rw [sum_add_distrib,← Finset.mul_sum,hr]
  simp only [w,← sum_div,R.exactSum,Mux.score,Mux.discount,cumulative,← Finset.mul_sum,
    Pi.zero_apply,ite_self]
  split <;> ring

variable {κ T : ℝ} {ρ : Radii P}

def run {Q : ∀ b, R.Input b} (h : ∀ b, Suitable R κ T ρ (Q b))
    (ho : (schedule U P κ ρ).OK T) :
    (schedule U P κ ρ).Run T (U.Z.coldLab U.P.v₀) where
  ok := ho
  live := true
  b := fun k => U.Z.b k
  scale := ⟨1,one_pos,fun _ => (one_mul _).symm⟩
  F := AlgebraicClosure E
  e := algebraMap E (AlgebraicClosure E)
  σ := U.S.arena.emb
  emb := rfl
  z k i t := ∏ j ∈ R.path i (R.slot i t),
    U.S.arena.x (Q (U.Z.b k)).w (some (.inl ⟨i,j⟩))
  av k i t := by
    let p := U.S.lab (U.Z.cold U.P.v₀ k)
    change p.av (∏ j ∈ R.path i (R.slot i t),
      U.S.arena.x (Q (U.Z.b k)).w (some (.inl ⟨i,j⟩))) = _
    have ha : U.S.arena.Generic p := U.S.generic_lab _
    simp_rw [map_prod,ha.av_x,← Real.exp_sum,sum_neg_distrib]
    exact congrArg (fun x : ℝ => Real.exp (-x)) ((h (U.Z.b k)).2.2.2 i t)

def output {Q : ∀ b, R.Input b} (h : ∀ b, Suitable R κ T ρ (Q b))
    (ho : (schedule U P κ ρ).OK T) : Bracket.Signal (run U R h ho) :=
  fun i k => (Q (U.Z.b k)).value U.S.arena i

omit [Nonempty X] in
theorem output_price {Q : ∀ b, InfinitePlace E → R.Input b} {v : InfinitePlace E}
    (h : ∀ b, Suitable R κ T ρ (Q b v))
    (ho : (schedule U P κ ρ).OK T) :
    Bracket.value (run U R h ho) (output U R h ho) = labPrice U R Q v := by
  unfold Bracket.value labPrice
  congr 1
  funext k
  unfold ColdProbe.price
  obtain ⟨he,ht,hH,_⟩ := h (U.Z.b k)
  rw [he,ht,hH]
  rfl

theorem paid_price {Q : ∀ b, InfinitePlace E → R.Input b} {v : InfinitePlace E}
    {ε : ℝ} (h : ∀ b, Suitable R κ T ρ (Q b v))
    (ho : (schedule U P κ ρ).OK T)
    (he : (schedule U P κ ρ).error T false ≤ ε/12)
    (ha : P.correction U.P.v₀ 0 (cumulative κ ρ) -
      (schedule U P κ ρ).joint_adjustment T ≤ ε/12)
    (hp : Bracket.Paid (run U R h ho) (output U R h ho) (ε/12)) :
    labPrice U R Q v - base P U.Z U.P.v₀ T ≤
      const U.Z.U (P.cost (U.Z.coldLab U.P.v₀) (P.discount κ) + radialCost P κ ρ + ε/4) := by
  have := Cone.costs
  have := bose
  have := profiles
  have hh := Bracket.paid_bound _ hp he ha
  rw [output_price U R h ho] at hh
  change labPrice U R Q v - base P U.Z U.P.v₀ T ≤ const U.Z.U
    ((if true then P.cost (U.Z.coldLab U.P.v₀) (P.discount κ) else 0) -
      P.correction U.P.v₀ 0 (cumulative κ ρ) + 3*(ε/12)) at hh
  rw [correction_eq,sub_neg_eq_add,show (3:ℝ)*(ε/12) = ε/4 by ring] at hh
  exact hh

end Erdos137.Relative.Multiplex.Routing
#print axioms Erdos137.Relative.Multiplex.Routing.suitable_shift
#print axioms Erdos137.Relative.Multiplex.Routing.paid_price

namespace Erdos137.Relative.Multiplex.Routing
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter Asymptotic NumberField
open scoped Classical BigOperators

variable {E X J D : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (U : Common E) {P : Mux E A J D N}
  (R : Routing P)

/-- Fixed archimedean radii suffice. Spacing can be chosen afterwards,
    since there are only finitely many archimedean places. The error in
    each reading is measured relative to its own residual capacity. -/
def Certified (V : Finset (FinPlace E)) (κ B ε : ℝ) : Prop :=
  ∃ ρ : InfinitePlace E → Radii P, ∃ᶠ T in atTop, ∃ C u : ℝ, 0 < u ∧
    ∃ (Q : ∀ b : ℕ, InfinitePlace E → R.Input b)
      (hq : ∀ v b, Suitable R κ T (ρ v) (Q b v)),
    (∀ v (ho : (schedule U P κ (ρ v)).OK T),
      Bracket.Paid (run U R (hq v) ho) (output U R (hq v) ho) (ε/12)) ∧
    ∃ᶠ k in U.Z.U, ∃ d : Sites U R κ T C u (U.Z.b k),
      Matches U R d (Q (U.Z.b k)) ρ ∧
      averageB U R d + (κ + (mass V + 1)*u) * markerFee P C +
        (𝔼 σ : E →+* ℂ, radialCost P κ (ρ (InfinitePlace.mk σ))) ≤ B + ε/2

theorem local_of_certified {V : Finset (FinPlace E)} {κ B ε : ℝ} (he : 0 < ε)
    (h : Certified U R V κ B ε) : Local U R V κ B ε := by
  obtain ⟨ρ,hρ⟩ := h
  apply local_of_concrete U R he
  have hr := eventually_all.mpr (fun v : InfinitePlace E =>
    Bracket.ready (schedule U P κ (ρ v)) (ε := ε/12) (by positivity))
  refine (hρ.and_eventually hr).mono ?_
  rintro T ⟨⟨C,u,hu,Q,hq,hp,hd⟩,ht⟩
  refine ⟨C,u,hu,Q,ρ,?_,hd⟩
  intro v
  obtain ⟨ho,hs,ha⟩ := ht v
  exact paid_price U R (hq v) ho hs ha (hp v ho)

theorem pf_certified [IsTotallyComplex E] (V : Finset (FinPlace E)) {κ B : ℝ} (hk : 0 < κ)
    (h : ∀ ε : ℝ, 0 < ε → Certified U R V κ B ε) :
    (∑ v ∈ V, v.place.weight * (P.cost (U.Z.coldLab U.P.v₀) 0 -
      U.Z.mean v κ (fun z => P.cost (U.Z.thermalLab hk z) 0) + P.dues κ v)) ≤
      P.cost (U.Z.coldLab U.P.v₀) (P.discount κ) - P.cost (U.Z.coldLab U.P.v₀) 0 + B :=
  R.pf U V hk (fun ε he => local_of_certified U R he (h ε he))

end Erdos137.Relative.Multiplex.Routing
#print axioms Erdos137.Relative.Multiplex.Routing.pf_certified

/- The packet can claim the residual of its own piece, including
   prefixes split at empty slots. No other piece is charged. -/
namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)

theorem column_toll [L.WindowLaws] [Bose] (i : D) (a : P.Piece i)
    {n : ℕ} {u B : ℝ} (z : Column n 0 u B) (hh : z.H = (S.curve T i a).H)
    (hp : ∀ m < n, ∃ (j : Fin (N+1)) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
      z.H - z.h m = t * (z.H - (S.curve T i a).level j) ∧
      (∑ k ∈ range (m+1), z.d k) = t * ((S.curve T i a).Q + (S.curve T i a).slope j)) :
    toll L a.val z.base ≤ excess R i := by
  refine le_trans (b := toll L a.val (S.curve T i a).resid) ?_ ?_
  · rw [← len_win L a.val z.radial_base,← len_win L a.val (R.ok.curve i a).radial_resid]
    refine Probe.len_mono (L.win_mono z.radial_base (R.ok.curve i a).radial_resid ?_)
    intro r _
    unfold Column.base
    rw [hh] at hp ⊢
    exact baseline_le (S.curve T i a) _ _ hp
  · unfold excess
    refine single_le_sum (f := fun p : P.Piece i => toll L p.val (S.curve T i p).resid)
      (fun p _ => ?_) (mem_univ a)
    have h := toll_resid L (Mux.Schedule.Run.focus P i p) (R.ok.curve i p)
    exact le_trans (Probe.defect_nonneg _ _) h.le

theorem aligned_toll [L.WindowLaws] [Bose] (i : D) (a : P.Piece i)
    {u B : ℝ} (z : Column (N+1) 0 u B) (hh : z.H = (S.curve T i a).H)
    (hl : ∀ j : Fin (N+1), z.h j.val = (S.curve T i a).level j)
    (hd : ∀ j : Fin (N+1), z.d j.val =
      increment (fun k => (S.curve T i a).Q + (S.curve T i a).slope k) j) :
    toll L a.val z.base ≤ excess R i := by
  apply column_toll R i a z hh
  intro m hm
  refine ⟨⟨m,hm⟩,1,zero_le_one,le_rfl,?_,?_⟩
  · rw [one_mul,← hl]
  · rw [one_mul]
    exact score_prefix (S.curve T i a) z.d hd ⟨m,hm⟩

end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.column_toll
#print axioms Erdos137.Relative.Multiplex.Bracket.aligned_toll

#print axioms Erdos137.Relative.Multiplex.Bracket.collect
#print axioms Erdos137.Relative.Multiplex.Bracket.ordinary
#print axioms Erdos137.Relative.Multiplex.Bracket.cascade
#print axioms Erdos137.Relative.Multiplex.Routing.correction_eq

end

/- The high-score outlet supplies the integrality required by
   both the full formal comparison and the ordinary power trial.
   Only its input polynomial, before the final affine map, needs
   global integral coefficients. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Outlet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Finset Newton NumberField Real
open scoped Classical BigOperators

variable {A X I K : Type} [Field A] [Field K] [NumberField K]
  [Fintype I] [Finite X] [Nonempty X] {ι : I → Type} [∀ i, Fintype (ι i)]
  {R : Wired A X ι} {j : K →+* A}
  (O : Outlet R) {w : Var X ι → ℝ} {M : ℝ} (S : Gauss.System j)

structure SafeProbe (u : Var X ι → ℝ) (m : ℝ) : Prop where
  high : ∀ x i, High (shiftWeight u m) 0 (O.V i * O.z x i)
  integral : ∀ x i, O.z x i ∈ intPoly _ _
  terminal : O.Scores u m

def probe (H : Plane) (h : O.SafeProbe w M) : ColdProbe A (Option (Var X ι)) I X where
  env := R.env
  tap := R.tap
  sep := R.separates
  H := H
  P i x := O.V i * O.z x i
  w := shiftWeight w M
  high i x := h.high x i
  integral i x := mul_mem (intPoly_X _) (h.integral x i)

variable {C ε t q : ℝ} {b : ℕ} {w₀ : ∀ i, ι i → ℝ}

structure Analysis [Fintype X] (j : K →+* A) (u : Var X ι → ℝ) (m : ℝ)
    (w₀ : ∀ i, ι i → ℝ) (C ε t q : ℝ) (b : ℕ) (v : InfinitePlace K) where
  safe : O.SafeProbe u m
  r : Option (Var X ι) → ℝ
  hs : t • r = shiftWeight u m - fill (extend X w₀ (fee C ε b)) +
    q • fill (extend X w₀ 0 - extend X w₀ (fee C ε b))
  hm : ∀ i k, u (.inr (i, k)) = fee C ε b i k.val
  B : ℝ
  Z : ℝ
  average : ∀ σ : A →+* ℂ, σ.comp j = v.embedding →
    ∀ z : Option (Var X ι) → ℂ, (∀ i, ‖z i‖ = exp (r i)) →
      ∃ (g : O.model.Regular (MvPolynomial.eval₂Hom σ z) C) (L : ℝ),
        ‖MvPolynomial.eval₂Hom σ z O.model.φ‖ ≤ exp L ∧ 0 ≤ L + Z ∧
        (𝔼 x, O.model.energy (MvPolynomial.eval₂Hom σ z) C g x) + L ≤ B

def site [Fintype X] {v : InfinitePlace K}
    (d : O.Analysis j w M w₀ C ε t q b v) : PlaceData S R w₀ C ε t q b v where
  model := O.model
  w₁ := shiftWeight w M
  radius := d.r
  shift := d.hs
  unchanged := d.hm
  f := O.input S (shiftWeight w M)
  bounded i x := (PriceAt.mem_int ..).mp ((d.safe.high x i).cold S le_rfl)
  integral := O.integral S d.safe.terminal
  B := d.B
  Z := d.Z
  average := d.average

omit [Finite X] [Nonempty X] in
theorem same_input [Fintype X] {v : InfinitePlace K} (H : Plane)
    (d : O.Analysis j w M w₀ C ε t q b v) :
    (O.probe H d.safe).value S.arena = (O.site S d).f := rfl

end Erdos137.Relative.Hermite.Outlet

namespace Erdos137.Relative.Multiplex.Routing
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter Asymptotic NumberField
open scoped Classical BigOperators

variable {E X J D : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (U : Common E) {P : Mux E A J D N}
  (R : Routing P)

abbrev ports (b : ℕ) := PowerPrice.Var (P.Assign b) R.ι

abbrev Terminal (T : ℝ) (b : ℕ) :=
  Outlet (R.experiment (algebraMap E (AlgebraicClosure E)) T b)

structure Stage (κ T C u : ℝ) (b : ℕ) (ρ : InfinitePlace E → Radii P) where
  out : InfinitePlace E → R.Terminal T b
  w : InfinitePlace E → R.ports b → ℝ
  m : InfinitePlace E → ℝ
  info : letI : Fintype (P.Assign b) := Fintype.ofFinite _
         ∀ v : InfinitePlace E, (out v).Analysis (algebraMap E (AlgebraicClosure E))
           (w v) (m v) (R.w T b) C u (κ/b) (κ/u) b v
  paths : letI : Fintype (P.Assign b) := Fintype.ofFinite _
          ∀ v i t, ∑ j ∈ R.path i (R.slot i t), R.edge (info v).r i j =
            (∑ k ∈ Iic t.1, ρ v i k) + if t.2.isSome then 0 else (P.win i).tau

namespace Stage
variable {R} {κ T C u : ℝ} {b : ℕ} {ρ : InfinitePlace E → Radii P}
  (d : R.Stage κ T C u b ρ)

def inputs (v : InfinitePlace E) : R.Input b :=
  letI : Fintype (P.Assign b) := Fintype.ofFinite _
  (d.out v).probe (up (Mux.height 1 T)) (d.info v).safe

def sites : Sites U R κ T C u b :=
  letI : Fintype (P.Assign b) := Fintype.ofFinite _
  fun v => (d.out v).site U.S (d.info v)

omit [Nonempty X] in
theorem matches_input : Matches U R (d.sites U) d.inputs ρ :=
  fun v => ⟨rfl,rfl,rfl,rfl,rfl,d.paths v⟩

include U in
omit [Nonempty X] in
theorem stage_suitable (v : InfinitePlace E) :
    Suitable R κ T (ρ v) (d.inputs v) :=
  suitable_shift U R (d.sites U) (d.matches_input U) v

end Stage
end Erdos137.Relative.Multiplex.Routing
#print axioms Erdos137.Relative.Hermite.Outlet.same_input
#print axioms Erdos137.Relative.Multiplex.Routing.Stage.stage_suitable

end

/- The zoom only needs the actual recurrence for sufficiently large
   seed lengths. Below that threshold use a zero polynomial with
   the same edge scores, by rescaling one positive length. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Routing
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Joint Newton Finset Filter Asymptotic NumberField
open scoped Classical BigOperators
variable {E X J D : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (U : Common E) {P : Mux E A J D N}
  (R : Routing P) {κ T C u : ℝ} {ρ : InfinitePlace E → Radii P}

def padding {b : ℕ} (T : ℝ) (Q : R.Input b) (n : ℕ) : R.Input n where
  env := P.rigEnv n
  tap := (P.rigTap 1 T true n).view
  sep := (P.rig (algebraMap E (AlgebraicClosure E)) 1 T true n).separates
  H := up (Mux.height 1 T)
  P _ _ := 0
  w := fill (PowerPrice.extend (P.Assign n) (fun i j => R.edge Q.w i j * b / n) 0)
  high _ _ := High.zero
  integral _ _ := zero_mem _

omit [Finite X] [Nonempty X] in
theorem padded {b : ℕ} (hb : 0 < b) {Q : R.Input b} {r : Radii P}
    (h : Suitable R κ T r Q) (n : ℕ) :
    Suitable R κ T r (padding R T Q n) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i t
  change (∑ j ∈ R.path i (R.slot i t), R.edge Q.w i j * b / n) = _
  rw [← sum_div,← sum_mul,h.2.2.2,div_mul_cancel₀ _ (Nat.cast_pos.mpr hb).ne']

structure Batch (κ T C u : ℝ) (ρ : InfinitePlace E → Radii P) where
  n : ℕ
  positive : 0 < n
  d : ∀ b : ℕ, n ≤ b → R.Stage κ T C u b ρ

namespace Batch
variable {R} (Q : R.Batch κ T C u ρ)

def inputs (b : ℕ) (v : InfinitePlace E) : R.Input b :=
  if h : Q.n ≤ b then (Q.d b h).inputs v else
    padding R T ((Q.d Q.n le_rfl).inputs v) b

include U in
omit [Nonempty X] in
theorem suitable (v : InfinitePlace E) (b : ℕ) :
    Suitable R κ T (ρ v) (Q.inputs b v) := by
  unfold inputs
  split
  · exact Stage.stage_suitable U _ v
  · exact padded R Q.positive (Stage.stage_suitable U _ v) _

def Charges (ε : ℝ) : Prop :=
  ∀ v (ho : (schedule U P κ (ρ v)).OK T),
    Bracket.Paid (run U R (Q.suitable U v) ho)
      (output U R (Q.suitable U v) ho) (ε/12)

def Height (V : Finset (FinPlace E)) (B ε : ℝ) : Prop :=
  ∃ᶠ k in U.Z.U, ∃ h : Q.n ≤ U.Z.b k,
    letI : Fintype (P.Assign (U.Z.b k)) := Fintype.ofFinite _
    (𝔼 σ : E →+* ℂ, κ * ((Q.d _ h).info (InfinitePlace.mk σ)).B) +
      (κ + (mass V + 1)*u) * markerFee P C +
      (𝔼 σ : E →+* ℂ, radialCost P κ (ρ (InfinitePlace.mk σ))) ≤ B + ε/2

theorem certified (V : Finset (FinPlace E)) (B ε : ℝ)
    (h : ∃ᶠ T in atTop, ∃ C u : ℝ, 0 < u ∧
      ∃ Q : R.Batch κ T C u ρ, Q.Charges U ε ∧ Q.Height U V B ε) :
    Certified U R V κ B ε := by
  refine ⟨ρ,h.mono ?_⟩
  rintro T ⟨C,u,hu,Q,hp,ha⟩
  refine ⟨C,u,hu,Q.inputs,Q.suitable U,hp,?_⟩
  refine ha.mono ?_
  rintro k ⟨hk,h⟩
  refine ⟨(Q.d _ hk).sites U,?_,h⟩
  have hi : Q.inputs (U.Z.b k) = (Q.d _ hk).inputs := by
    funext v
    rw [inputs,dite_eq_left hk]
  rw [hi]
  exact Stage.matches_input U _

end Batch
end Erdos137.Relative.Multiplex.Routing
#print axioms Erdos137.Relative.Multiplex.Routing.Batch.certified
