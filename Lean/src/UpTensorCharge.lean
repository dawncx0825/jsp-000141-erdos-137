import UpTensorLedger

namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {m : P → ℕ} {n : ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  (e : Fin n ≃ (∀ i, Fin (m i)))
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter ProbeCalculus.BProbe
open scoped BigOperators
variable {α β : Type}

variable (R : Ledger K P α β m) (N : ℕ)
  [IsGalois ℚ K] [Profiles] {v : FinPlace K} {B : ℝ}
  {Y : Type} [Fintype Y] [Nonempty Y] {A : Env Y}
  {κ : ℝ} (L : ScaledModel v κ) (c : Cut)
  (Φ : ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  {ξ : Type} [Fintype ξ] (F : ξ → Type)
  [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]

def output (j : Fin n) := Φ (productRow M e j)

def evalAt {W : World L.series} (x : W.Val (fun _ => Y)) :
    ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] W.Val (fun _ => 𝓞 K) where
  toFun r l w := Φ r (x l w)
  map_add' _ _ := by funext l w; simp
  map_smul' _ _ := by funext l w; simp

theorem tensor_charge {d H : ℝ} (hn : 1 ≤ N) (hκ : 0 < κ)
    (he : Monotone e.symm) (h : Sound M R N v B)
    (hd : 0 ≤ d) (hH : d ≤ H)
    (δ : ξ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ d + δ i ≤ H)
    (f : ∀ i, 𝓞 K →+ F i) (y : (ModO K (v.resPrime.val^N) × (∀ i, F i)) → 𝓞 K)
    (hy : ∀ x, modO _ (y x) = x.1) (hy' : ∀ x i, f i (y x) = x.2 i)
    (V : Read L.series (fun _ => A)) (i : Fin n)
    (ha : A.Typed c.I (output M e Φ i))
    {k : ℕ} (hk : k.Coprime v.resPrime.val) (hf : k.Coprime (Nat.card (∀ i, F i)))
    (hbase : ∀ W : World L.series, ∀ x, W.Sees V x →
      W.HasTapMod c d 0 (fun l z => output M e Φ i (x l z)))
    (hprev : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ j < i,
      W.HasTapMod c H 0 (fun l z => output M e Φ j (x l z)))
    (hm : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ u ∈ R.U, ∀ a ∈ R.slots u,
      ∀ l, 0 < R.q u a l →
      let z := fun t w => Φ (sliceRow M e i (R.pos u) (Pi.single l 1)) (x t w)
      Cold.Emits L W (R.τ u a) c.J (Cold.physical v.resPrime (R.shift u) (R.D u a))
        (R.q u a l) H z ∧ W.Typed c.J z)
    (haux : ∀ W : World L.series, ∀ x, W.Sees V x →
      W.Supplies c (Cold.auxTaps F L.series c.J d δ)
        (fun l z a => f a (output M e Φ i (x l z)))) :
    (V ⊔ Read.tapMod c H 0 (output M e Φ i)).cost - V.cost +
      scale L.U c.J ((H-d) * deduction M e R N i +
        ∑ a, δ a * Real.log (Nat.card (F a))) ≤
      (Cold.sectorPad V c d H (output M e Φ i) (fun z => k • y z)).cost -
        (V.prod (Read.tap (up d) (fun _ => id) :
          Read L.series (fun _ => Env.atom c.J (ModO K (v.resPrime.val^N) × (∀ a, F a))))).cost := by
  obtain ⟨P₀,hP⟩ := Jets.lower K (Jets.prisms K) v
  obtain ⟨b,T,hT,hb,hs,hN⟩ := Jets.available hP L hκ (need κ R.envelope H)
    (R.U.sup R.shift) (2*N)
  have C : Chart b κ R.envelope H := ⟨hκ,h.short,hd.trans hH,hb⟩
  have hs' : ∀ k ∈ R.U, R.shift k ≤ b.shifts := fun _ hu => (le_sup hu).trans hs
  rw [deduction_eq M e R N h]
  refine Cold.charge T c C R.U R.shift R.cluster R.slots (fun k a => emb v (R.τ k a))
    R.D N (fun k a => extent M e i (R.pos k) (R.q k a) N) F hs' hn hN
    R.bound R.inside ?_ ((discr_norm v).trans h.disc) R.sep ?_ hd hH δ hδ f y hy hy'
    V (output M e Φ i) ha (coprime_more (K:=K) (p:=v.resPrime) F hk hf) hbase ?_ haux
  · intro u _ a _
    exact (extent_spec M e i _ (R.q u a) N (p:=v.resPrime) (h.unit _)
      h.basic (h.small _) (h.prime _) b.n).1
  · intro u hu a ha l hl hal heq
    exact R.apart u hu ha hl hal (emb_inj v heq)
  intro W x hx u hu a ha hpos
  refine slice_jet M e T (evalAt L Φ (W:=W) x) i (R.pos u) (R.q u a) N he (h.unit _)
    h.basic (h.small _) (h.prime _) (hs' u hu) hN C.height (C.wants C.height).1
    (hprev W x hx) ?_ hpos
  intro l hl
  obtain ⟨hemit,ht⟩ := hm W x hx u hu a ha l hl
  have hj := (Nat.mul_le_mul_left 2 (h.order u hu a ha l)).trans hN
  exact ⟨hj,Cold.Emits.realizes hT C (hs' u hu) C.height hj hemit ht
    (hx.assigns.zero.map (fun _ => Φ (sliceRow M e i (R.pos u) (Pi.single l 1))))⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.tensor_charge
