import ScalarFrameChargedData

namespace Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Up
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {K I J Y : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Finite Y] [Nonempty Y] {A : Env Y} [Profiles]
  {t : ℝ} (m : Mesh t) {v : FinPlace K}
  {κ H d : ℝ} (L : ScaledModel v κ) (c : Cut)
  (s : ℕ) {w : ℝ} (hw : 0 < w)
  {n : ℕ} (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
  (q : Gal(K/ℚ) → ↥m.s → I → ℕ)
  (Φ : (I ⊕ Coordinates n J → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  {ξ : Type} [Fintype ξ] (F : ξ → Type)
  [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]

def serialWeight (N : ℕ) (i : FeeIndex I n J) : ℝ :=
  ∑ τ, ∑ e, item M o (q τ e) N i * (m.band e).len

theorem serial_block (N : ℕ) (c : Option J) :
    let key := pureKey I n o
    (∑ i, if key (arrange key i) = o c+1 then serialWeight m M o q N i else 0) =
      pureBeta m N o (coeRows M) q c := by
  intro key
  unfold serialWeight pureBeta
  trans ∑ i, ∑ τ, ∑ x,
      (if key (arrange key i) = o c+1 then item M o (q τ x) N i else 0) * (m.band x).len
  · refine sum_congr rfl fun i _ => ?_
    by_cases e : key (arrange key i) = o c+1 <;> simp [e]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul]
  exact congrArg (· * (m.band x).len) (block_jets M o (q τ x) N c)

theorem physical_charge (N : ℕ) (hn : 1 ≤ N)
    (hκ : 0 < κ) (hband : t ≤ v.resPrime.val)
    {R : ℝ} (hb : 1 ≤ R) (hM : ∀ i (e : K →ₐ[ℚ] ℂ) j, ‖e (M i j:K)‖ ≤ R)
    (hp : (2*R)^(3^(Fintype.card (I ⊕ Coordinates n J))*Module.finrank ℚ K) < v.resPrime.val)
    (hq : ∀ τ e a, q τ e a ≤ N) (hu : v.abv (discr K) = 1)
    (hd : 0 ≤ d) (hH : d ≤ H)
    (δ : ξ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ d + δ i ≤ H)
    (f : ∀ i, 𝓞 K →+ F i) (y : (ModO K (v.resPrime.val^N) × (∀ i, F i)) → 𝓞 K)
    (hy : ∀ x, modO _ (y x) = x.1) (hy' : ∀ x i, f i (y x) = x.2 i)
    (V : Read L.series (fun _ => A)) (i : FeeIndex I n J)
    (ha : A.Typed c.I (serial M o Φ i))
    {k : ℕ} (hk : k.Coprime v.resPrime.val) (hf : k.Coprime (Nat.card (∀ i, F i)))
    (hbase : ∀ W : World L.series, ∀ x, W.Sees V x →
      W.HasTapMod c d 0 (fun l z => serial M o Φ i (x l z)))
    (hprev : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ j < i,
      W.HasTapMod c H 0 (fun l z => serial M o Φ j (x l z)))
    (hm : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ τ e a, 0 < q τ e a →
      Cold.Emits L W τ c.J (Cold.physical v.resPrime s ((m.band e).scale w hw))
        (q τ e a) H (fun l z => Φ (Pi.single (.inl a) 1) (x l z)))
    (htype : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ τ e a, 0 < q τ e a →
      W.Typed c.J (fun l z => Φ (Pi.single (.inl a) 1) (x l z)))
    (haux : ∀ W : World L.series, ∀ x, W.Sees V x →
      W.Supplies c (Cold.auxTaps F L.series c.J d δ)
        (fun l z a => f a (serial M o Φ i (x l z)))) :
    (V ⊔ Read.tapMod c H 0 (serial M o Φ i)).cost - V.cost +
      scale L.U c.J ((H-d) * serialWeight m M o q N i +
        ∑ a, δ a * Real.log (Nat.card (F a))) ≤
      (Cold.sectorPad V c d H (serial M o Φ i) (fun z => k • y z)).cost -
        (V.prod (Read.tap (up d) (fun _ => id) :
          Read L.series (fun _ => Env.atom c.J (ModO K (v.resPrime.val^N) × (∀ a, F a))))).cost := by
  obtain ⟨P,b,T,r,hT,C,hs,hN,hr,_⟩ := obtain_data m L s hw M o q N hκ
    (hd.trans hH) hband hb hM hp
  have hweight : serialWeight m M o q N i = weight m r i := by
    exact sum_congr rfl fun τ _ => sum_congr rfl fun e _ =>
      congrArg (· * (m.band e).len) (hr τ e i).2.1
  rw [hweight]
  refine graph_charge m T c C (emb v) s hw M o q r Φ F N hn hN hr
    (emb_inj v) hs le_rfl ((discr_norm v).trans hu) hd hH δ hδ f y hy hy' V i ha
    (coprime_more (K:=K) (p:=v.resPrime) F hk hf) hbase hprev ?_ haux
  intro W x hx τ e a hqa
  have hj := (Nat.mul_le_mul_left 2 (hq τ e a)).trans hN
  exact ⟨hj, Cold.Emits.realizes hT C hs C.height hj (hm W x hx τ e a hqa)
    (htype W x hx τ e a hqa) (hx.assigns.zero.map (fun _ => Φ (Pi.single (.inl a) 1)))⟩

end
end Erdos137.Scalar.Frame.Polar
