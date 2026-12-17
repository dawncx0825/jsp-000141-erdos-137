import GeomOrdinaryLedger
import GeomPriceAll

/- Fix a single schedule of logarithmic radii. A marker row pays
   exactly its scaled diagonal term, and the ordinary rows contribute
   exactly their recorded fees after averaging. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Posted
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Joint Real NumberField Filter
open scoped Classical BigOperators
variable {D E X : Type} [Field E] [NumberField E] [Fintype D]
  {A : Env X} {κ : ℝ} (G : Plan E A) (P : Mux E A Unit D 1)
  (hk : 0 < κ) (g : Factor) {n : ℕ}

def lower (v : InfinitePlace E) (c : G.Col) :=
  let B := G.group c.1
  log (√(B.gain κ g) * B.lower hk v.embedding c.2.2)

def upper (v : InfinitePlace E) (c : G.Col) :=
  let B := G.group c.1
  log (B.upper hk v.embedding c.2.2 / √(B.gain κ g))

variable [Finite X]

def marks (v : InfinitePlace E) :=
  ∑ j, ∑ i, (G.group j).gain κ g * (G.group j).nodeBill hk i v.embedding

def rate (v : InfinitePlace E) (i : D) :=
  edgeFee (g.val * P.weight i) (g.val * Clock.q P i)
    (Ordinary.low P g v i) (-Ordinary.low P g v i)

def bill (v : InfinitePlace E) (c : G.Col) :=
  edgeFee (g.val * (G.win c).cut.I.mass / (G.band c).lo)
    (g.val * (G.win c).cut.I.mass / (G.band c).hi)
    (lower G hk g v c) (upper G hk g v c)

theorem labelled (v : InfinitePlace E) :
    marks G hk g v + ∑ c, bill G hk g v c = G.sheet hk g v := by
  rw [marks,Fintype.sum_sigma,Plan.sheet,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [Batch.copyPrice]
  congr 1
  unfold Pieces.price
  rw [Finset.sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have eq : (G.group j).gain κ g * κ = g.val * ((G.group j).I i).mass := by
    rw [(G.group j).mass,Batch.gain,div_mul_cancel₀ _ hk.ne',mul_comm]
  simp only [bill,Plan.win,Plan.band,Win.marker,Cut.full,lower,upper,
    Pieces.p,Pieces.q,eq,edgeFee,entropy]
  ring

variable [DecidableEq D]

def ledger (n : ℕ) : Ledger E (D ⊕ G.Col) n where
  low v s := Sum.elim (Ordinary.low P ((G.mux P).factor g s) v)
    (lower G hk ((G.mux P).factor g s) v)
  high v s := Sum.elim (fun i => -Ordinary.low P ((G.mux P).factor g s) v i)
    (upper G hk ((G.mux P).factor g s) v)
  energy v s := (∑ i, Ordinary.mass P ((G.mux P).factor g s) i / 2) +
    marks G hk ((G.mux P).factor g s) v

omit [DecidableEq D] in
theorem ordinary_sum (v : InfinitePlace E) :
    (∑ i, Ordinary.mass P g i / 2) + ∑ i, rate P g v i =
      g.val * ((∑ i, (Cmd.win (P.win i) (P.base i)).fee) +
        ∑ i, Ordinary.debt v (P.win i) (P.base i) (P.top i 0)) := by
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => Ordinary.edge_eval P g v i

variable [Nonempty X] {Y : Joint.Rows E A}

omit [DecidableEq D] in
theorem site (h : Exact P (G.rest + Y.test hk)) (s : WindowProtocol (D ⊕ G.Col) n)
    (v : InfinitePlace E) :
    (ledger G P hk g n).site (G.mux P) g v s =
      ((G.mux P).factor g s).val * ((G.rest + Y.test hk).fee +
        weigh (Ordinary.debt v) (G.rest + Y.test hk)) +
        G.sheet hk ((G.mux P).factor g s) v := by
  let a := (G.mux P).factor g s
  rw [Ledger.site,Fintype.sum_sum_type]
  have hb : (∑ c : G.Col, Clock.rowFee (G.mux P) g ((ledger G P hk g n).low v)
      ((ledger G P hk g n).high v) s (.inr c)) = ∑ c, bill G hk a v c := by
    refine sum_congr rfl fun c _ => ?_
    change edgeFee (a.val * ((G.win c).cut.I.mass / (G.band c).lo))
      (a.val * ((G.win c).cut.I.mass / (G.band c).hi)) _ _ = _
    rw [← mul_div_assoc,← mul_div_assoc]
    rfl
  rw [hb,← h.fee,← h.weights,← ordinary_sum,← labelled]
  exact add_add_add_comm _ _ _ _

omit [DecidableEq D] in
theorem covered (hp : G.rest.Pure) (h : Exact P (G.rest + Y.test hk)) :
    (ledger G P hk g n).Covered (G.mux P) G Y hk g := by
  intro s
  apply le_of_eq
  simp_rw [site G P hk g h s,mul_add,expect_add_distrib]
  simp only [map_add (Test.fee),Fintype.expect_const]
  have he := Ordinary.debt_eval hk G.rest hp Y
  rw [← he]
  simp only [mul_left_comm κ ((G.mux P).factor g s).val,← mul_expect]
  ring

variable (W : Joint.Common E)

/-- The outstanding simultaneous realization statement. Its data
    contain no nominal comparison, auxiliary row bounds or limits
    in the size of a marker. -/
def Realization (W : Joint.Common E) (κ : ℝ) (hk : 0 < κ) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (G : Plan E A) {D : Type} [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1),
      ∃ b : D ⊕ G.Col → ℝ, ∀ᶠ n in atTop, ∀ g : Factor,
        (ledger G P hk g n).Supply (G.mux P) W g κ b

omit [DecidableEq D] in
theorem price [IsTotallyComplex E] (h : Realization W κ hk)
    (hp : G.rest.Pure) (ha : ∀ i, (G.group i).Admissible) :
    ∀ Y : Joint.Rows E A, Target W.P Erdos137.Up.loose G Y hk := by
  refine all_rows W hk ?_ G hp ha
  intro Z _ _ B M R hm _ I _ _ Q hQ
  obtain ⟨b,hb⟩ := h M Q
  exact ⟨b,hb.mono (fun m h₁ a => ⟨ledger M Q hk a m,covered M Q hk a hm hQ,h₁ a⟩)⟩

end Erdos137.Relative.Multiplex.Posted
#print axioms Erdos137.Relative.Multiplex.Posted.covered
#print axioms Erdos137.Relative.Multiplex.Posted.price
