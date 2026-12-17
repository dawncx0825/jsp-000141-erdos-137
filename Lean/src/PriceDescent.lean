import PriceJoint
import OAI.NumberTheory.Beal.JetBounds.OverlapDescent

/- Uniform descent on a tuple for arbitrary orders. Adapted from OpenAI math
d8a83e95, OAI/NumberTheory/Beal/JetBounds/OverlapDescent.lean (Apache 2.0).
Each slot can have its own strip and its own additive input row. -/
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j e l : ℕ} {g : Strip b}

theorem jet_kill_const (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    (hl : g.Low (e * threshold p s.1)) (he : e*j ≤ l) :
    T.C.star ((p.val ^ l : ℕ) : P.R) (T.jet I s j g) = ⊥ := by
  let a := (p.val : P.R)
  let t := P.teich s.1 p.val
  have k := T.C.kill_down (T.jet_le I s j g) (T.kill_teich_p_pow I _ _ hl)
  have d : P.eta s ∣ a - t := (P.xi_def s.1) ▸ P.eta_dvd_xi s
  have d' : P.eta s ^ j ∣ (a^e - t^e)^j :=
    pow_dvd_pow_of_dvd (d.trans (sub_dvd_pow_sub_pow ..)) j
  have d'' : t^e ∣ (a^e)^j - (a^e - t^e)^j :=
    (dvd_of_eq (sub_sub_cancel (a^e) (t^e)).symm).trans (sub_dvd_pow_sub_pow ..)
  rw [Nat.cast_pow]
  refine T.C.kill_dvd ?_ (pow_dvd_pow a he)
  rw [pow_mul,T.C.star_congr (T.C.kill_dvd k d'')]
  exact T.C.kill_dvd (jet_kill T I hs hj g) d'

variable {α β : Type} [Finite β]
  (S : Finset α) (σ : α → Jets.Slot p K) (m : α → ℕ) (G : α → Strip b)
  (R : α → (β → b.alphabet K) →+ b.alphabet K)

def tupleJets : BProbe L I (fun _ => β → b.alphabet K) :=
  S.sup fun a => ((T.jet I (σ a) (m a) (G a)).pull T.lit).pull (fun _ => R a)

def scaleTuple (n : ℕ) (i : ι) : (β → b.alphabet K) →+ (β → b.alphabet K) :=
  AddMonoidHom.pi fun k => (mulBy (n : 𝓞 K) i).comp (Pi.evalAddMonoidHom _ k)

omit [NumberField K] [Finite β] in
theorem scaleTuple_map (n : ℕ) (r : (β → b.alphabet K) →+ b.alphabet K)
    (a : ι) (x : β → b.alphabet K) :
    r (scaleTuple n a x) = mulBy (n : 𝓞 K) a (r x) := by
  have hz (a : ι) (y : b.alphabet K) : mulBy (n : 𝓞 K) a y = n • y := by
    change modO _ (n : 𝓞 K) * y = n • y
    rw [map_natCast,nsmul_eq_mul]
  rw [hz,← map_nsmul]
  exact congrArg r (funext fun _ => hz a _)

theorem jet_tilt_le (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (hm : 0 < j)
    {a : P.R} (ha : P.ev s a ≠ 0) (g : Strip b) :
    T.jet I s j (g.tilt (j * P.w s a)) ≤ T.C.star a (T.jet I s j g) := by
  obtain ⟨z,c,hz,hz₀,hw,hd,_⟩ := complement P {()} (fun _ => s) (fun _ => j)
    (fun _ _ => hm) (fun _ _ => ha)
  have hk := T.C.kill_dvd (jet_kill T I hs hj g) (hd () (mem_singleton_self _))
  have ht : T.C.star (a*c) (T.jet I s j g) = T.jet I s j (g.tilt (j * P.w s a)) := by
    rw [← T.C.star_congr hk,T.jet_teich I _ _ hz hz₀,hw]
    simp [toll]
  rw [← ht]
  exact T.C.star_anti (T.stable_jet I s j g) (dvd_mul_right ..)

theorem flat_tilt {D : Band} {f : Strip b} {U H t : ℝ}
    (hf : f.Flat D U) (hg : g.Flat D H) (ht : 0 ≤ t) (hh : t ≤ D.lo * (H-U)) :
    f ≤ g.tilt t := by
  refine Strip.le_of_pos fun r hr => ?_
  rw [Strip.tilt_apply g ht hr]
  by_cases h : r ∈ D
  · rw [hf.of_mem h,hg.of_mem h]
    have h0 : 0 ≤ H-U := nonneg_of_mul_nonneg_right (ht.trans hh) D.pos
    have h1 : t/r ≤ H-U := (div_le_iff₀' hr).mpr
      (hh.trans (mul_le_mul_of_nonneg_right h.1 h0))
    exact le_max_of_le_right (by linarith only [h1])
  rw [hf.2 r hr,D.up_of_notMem _ _ h]
  exact le_max_left ..

theorem tuple_pull (n : ℕ) (A : BProbe L I (fun _ => b.alphabet K))
    (r : (β → b.alphabet K) →+ b.alphabet K) :
    (A.pull (fun _ => r)).pull (scaleTuple n) =
      (A.pull (mulBy (n : 𝓞 K))).pull (fun _ => r) := by
  rw [pull_pull,pull_pull]
  exact pull_congr A (.of_forall (scaleTuple_map n r))

theorem tupleJets_cover (n : ℕ) (hn : n ≠ 0) (F : α → Strip b)
    (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2*m i ≤ b.n)
    (hm : ∀ i ∈ S, 0 < m i)
    (hf : ∀ i ∈ S, F i ≤ (G i).tilt (m i * P.w (σ i) (n : P.R))) :
    tupleJets T I S σ m F R ≤ (tupleJets T I S σ m G R).pull (scaleTuple n) := by
  rw [tupleJets,tupleJets,pull_finset_sup]
  refine Finset.sup_le fun i hi => Finset.le_sup_of_le hi ?_
  have ha : P.ev (σ i) (n : P.R) ≠ 0 := by rw [map_natCast]; exact_mod_cast hn
  have h := (T.jet_mono I (σ i) (m i) (hf i hi)).trans
    (jet_tilt_le T I (hs i hi) (hj i hi) (hm i hi) ha (G i))
  rw [tuple_pull,T.lit_mulBy,map_natCast]
  exact pull_mono _ (pull_mono _ h)

theorem tupleJets_kill (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hj : ∀ i ∈ S, 2*m i ≤ b.n)
    (hl : ∀ i ∈ S, (G i).Low (e * threshold p (σ i).1)) (he : ∀ i ∈ S, e*m i ≤ l) :
    (tupleJets T I S σ m G R).pull (scaleTuple (p.val^l)) = ⊥ := by
  rw [tupleJets,pull_finset_sup]
  refine le_bot_iff.mp (Finset.sup_le fun i hi => ?_)
  let n := p.val^l
  let A := (T.jet I (σ i) (m i) (G i)).pull T.lit
  have h : A.pull (mulBy (n : 𝓞 K)) = ⊥ := by
    unfold A
    rw [T.lit_mulBy,map_natCast,jet_kill_const T I (hs i hi) (hj i hi) (hl i hi) (he i hi),pull_bot]
  change (A.pull (fun _ => R i)).pull (scaleTuple n) ≤ ⊥
  rw [tuple_pull,h,pull_bot]

theorem tupleJets_descend {U : ℝ} (hu : 0 ≤ U)
    (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2*m i ≤ b.n)
    (hl : ∀ i ∈ S, (G i).Low (e * threshold p (σ i).1)) (he : ∀ i ∈ S, e*m i ≤ l)
    (hd : p.val ^ l ∣ p.val ^ b.n)
    {A : BProbe L I (fun _ => β → b.alphabet K)}
    (ha : A ≤ tupleJets T I S σ m G R) (hc : A.Ceil U) :
    ∃ Q : BProbe L I (fun _ => β → ModO K (p.val ^ l)),
      Q.pull (FlagOverlap.lower hd) = A ∧ Q.Ceil U ∧ Q.cap = A.cap := by
  have h := tupleJets_kill T I S σ m G R hs hj hl he
  obtain ⟨Q,hQ,hc'⟩ := exists_descend hu hc (FlagOverlap.lower hd) (FlagOverlap.surj_lower _ hd)
    (scaleTuple (p.val^l)) (le_bot_iff.mp ((pull_mono _ ha).trans_eq h)) (by
      intro i x hx
      choose y hy using fun k => down_ker hd i (x k) (congrFun hx k)
      exact ⟨y, funext hy⟩)
  exact ⟨Q,hQ,hc',by rw [← hQ,cap_pull _ _ (FlagOverlap.surj_lower _ hd)]⟩

end
end Erdos137.Price
#print axioms Erdos137.Price.tupleJets_descend
