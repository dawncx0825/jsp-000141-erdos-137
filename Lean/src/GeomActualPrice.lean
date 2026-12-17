import GeomActualRun

/- Conditional joint price. The remaining construction has only to
   supply the marked polynomial output and its live lifts. The outer
   choices of all scales, energy normalization and packet errors
   are made here. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators Topology
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} {κ C M δ ε T u : ℝ}
  (hk : 0 < κ) [Fintype X] [Nonempty X] (U : Joint.Common E)

structure Dial (C : ℝ) (n : ℕ) (M T u ε : ℝ) (v : InfinitePlace E) (m : Mark G) where
  positive : 0 < M
  r : ℝ
  B : ℝ
  base : 0 < r
  width : 0 < B
  reserve : M ≤ B/2*r
  ready : (setup G P g U positive.le m (rad G P g hk C v n) κ C).Ready ε u B r T
  order : Ordered G P g m C (rad G P g hk C v n) κ M T

abbrev Tuning (C : ℝ) (n : ℕ) (M T u ε : ℝ) :=
  ∀ v m, Dial G P g hk U C n M T u ε v m

omit [Nonempty X] in
theorem tuning (C : ℝ) (n : ℕ) (hM : 0 < M) (he : 0 < ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ T in atTop, Nonempty (Tuning G P g hk U C n M T u ε) := by
  have ht (v : InfinitePlace E) (m : Mark G) :
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ T in atTop, Nonempty (Dial G P g hk U C n M T u ε v m) := by
    obtain ⟨r,B,hr,hB,hm,h⟩ := inner G P g U m C (rad G P g hk C v n) κ hM.le he
    exact h.mono fun _ hu => hu.mono fun _ hT =>
      ⟨⟨hM,r,B,hr,hB,hm,hT.1,hT.2⟩⟩
  filter_upwards [eventually_all.mpr fun v => eventually_all.mpr (ht v)] with u hu
  filter_upwards [eventually_all.mpr fun v => eventually_all.mpr (hu v)] with T hT
  exact ⟨fun v m => Classical.choice (hT v m)⟩

def Lifted (d : Tuning G P g hk U C n M T u ε) (S : Series G P g hk C n M T u δ) :=
  ∀ v (ho : (Routing.schedule U ((G.mux P).grid g n) κ (rad G P g hk C v n)).OK T)
    (m : Mark G), Nonempty
    ((setup G P g U (d v m).positive.le m (rad G P g hk C v n) κ C).Witness (d v m).ready
      (Routing.run U _ (S.batch.suitable U v) ho)
      (Routing.output U _ (S.batch.suitable U v) ho)
      (Clock.last (D ⊕ G.Col) n + 2) (Clock.beginAt (pin G D m)))

set_option maxHeartbeats 460000 in
theorem packets {d : Tuning G P g hk U C n M T u ε} {S : Series G P g hk C n M T u δ}
    (h : Lifted G P g hk U d S) : Packets G P g U S.batch (fun _ => ε) := by
  have := Cone.costs
  have := bose
  have := profiles
  intro v ho m
  obtain ⟨w⟩ := h v ho m
  let he := S.batch.suitable U v
  exact Bracket.Blueprint.packet
    (setup G P g U (d v m).positive.le m (rad G P g hk C v n) κ C)
    (d v m).ready (Routing.run U (routing G P g n) he ho)
    (Routing.output U (routing G P g n) he ho)
    (d v m).width.le (Clock.final_time (pin G D m) (n := n)) w

def Construction (n : ℕ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ →
  ∀ᶠ C : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
  ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ T in atTop, 0 < u →
    (∀ v, Good G P g hk C v n M δ) →
    ∀ d : Tuning G P g hk U C n M T u ε,
      ∃ S : Series G P g hk C n M T u δ, Lifted G P g hk U d S

theorem supply (h : Construction G P g hk U n) :
    (Calibrated.ledger G P hk g n).Supply (G.mux P) U g κ (tail G P) := by
  refine ⟨routing G P g n,fun ε he => ?_⟩
  let e := (ε/12) / ((Fintype.card (Mark G) : ℝ)+1)
  let δ := ε/(8*κ)
  have he' : 0 < e := by unfold e; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hb : (∑ _m : Mark G, e) ≤ ε/12 := by
    simp only [sum_const,card_univ,nsmul_eq_mul,e]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [h e δ he' hd] with C hC
  obtain ⟨M,hM,hg,hp⟩ := (hC.and ((eventually_all.mpr
    (fun v => late_good G P g hk C v n hd)).and (eventually_gt_atTop 0))).exists
  filter_upwards [hM,tuning G P g hk U C n hp he',self_mem_nhdsWithin] with u hu ht hu'
  refine (hu.and ht).frequently.mono ?_
  rintro T ⟨hT,⟨d⟩⟩
  obtain ⟨S,hS⟩ := hT hu' hg d
  exact ⟨S.batch,charges G P g U _ S.shifted _ hb (packets G P g hk U hS),
    S.norms U (by unfold δ; field_simp; linarith)⟩

def Built (U : Joint.Common E) (κ : ℝ) (hk : 0 < κ) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] {A : Env X}
    (G : Joint.Plan E A) {D : Type} [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1),
    ∀ᶠ n in atTop, ∀ g : Factor, Construction G P g hk U n

theorem realization (h : Built U κ hk) : Calibrated.Realization U κ hk := by
  intro X _ _ A G D _ _ P
  let := Fintype.ofFinite X
  exact ⟨tail G P,(h G P).mono fun n hn g => supply G P g hk U (hn g)⟩

theorem price [IsTotallyComplex E] (h : Built U κ hk)
    (hp : G.rest.Pure) (ha : ∀ i, (G.group i).Admissible) :
    ∀ Y : Joint.Rows E A, Joint.Target U.P Erdos137.Up.loose G Y hk :=
  Calibrated.price G hk U (realization hk U h) hp ha

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.supply
#print axioms Erdos137.Relative.Multiplex.Gather.realization
#print axioms Erdos137.Relative.Multiplex.Gather.price
