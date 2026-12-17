import ScalarFrameProductInputs

namespace Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Up
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical BigOperators
noncomputable section
variable {K I J Y : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype Y] [Nonempty Y] {A : Env Y} [Profiles]
  {t : ℝ} (m : Mesh t) {v : FinPlace K}
  {κ : ℝ} (L : ScaledModel v κ) (c : Cut)
  (s : ℕ) {w : ℝ} (hw : 0 < w)
  {n : ℕ} (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
  (q : Gal(K/ℚ) → ↥m.s → I → ℕ)
  (Φ : (I ⊕ Coordinates n J → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  {ξ : Type} [Fintype ξ] (F : ξ → Type)
  [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]

theorem product_sweep (N : ℕ) (hn : 1 ≤ N)
    (hκ : 0 < κ) (hband : t ≤ v.resPrime.val)
    {R : ℝ} (hb : 1 ≤ R) (hM : ∀ i (e : K →ₐ[ℚ] ℂ) j, ‖e (M i j:K)‖ ≤ R)
    (hp : (2*R)^(3^(Fintype.card (I ⊕ Coordinates n J))*Module.finrank ℚ K) < v.resPrime.val)
    (hq : ∀ τ e a, q τ e a ≤ N) (hu : v.abv (discr K) = 1)
    (d H : FeeIndex I n J → ℝ) (hd : ∀ i, 0 ≤ d i) (hH : ∀ i, d i ≤ H i) (hmono : Antitone H)
    (δ : FeeIndex I n J → ξ → ℝ) (hδ : ∀ i a, 0 ≤ δ i a ∧ d i + δ i a ≤ H i)
    (f : ∀ i, 𝓞 K →+ F i) (y : (ModO K (v.resPrime.val^N) × (∀ i, F i)) → 𝓞 K)
    (hy : ∀ x, modO _ (y x) = x.1) (hy' : ∀ x i, f i (y x) = x.2 i)
    (V : Read L.series (fun _ => A))
    (ha : ∀ i, A.Typed c.J (signal Φ i))
    {k : ℕ} (hk : k.Coprime v.resPrime.val) (hf : k.Coprime (Nat.card (∀ i, F i)))
    (hbase : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, W.HasTapMod c (d i) 0 (fun l z => serial M o Φ i (x l z)))
    (hm : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i τ e a, 0 < q τ e a →
      Cold.Emits L W τ c.J (Cold.physical v.resPrime s ((m.band e).scale w hw))
        (q τ e a) (H i) (fun l z => Φ (Pi.single (.inl a) 1) (x l z)))
    (haux : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i,
      W.Supplies c (Cold.auxTaps F L.series c.J (d i) (δ i))
        (fun l z a => f a (serial M o Φ i (x l z))))
    (hk0 : 0 < k)
    {G : ℝ} (hG : 1 ≤ G) (hnoise : ∀ (σ : K →+* ℂ) z, ‖σ (y z)‖ ≤ G)
    (S : (K →+* ℂ) → I ⊕ Coordinates n J → ℝ) (hS : ∀ σ j, 0 < S σ j)
    {D : I ⊕ Coordinates n J → Type} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    (e : Y ≃ ∀ j, D j) (r : ∀ j, D j → 𝓞 K)
    (hr : ∀ j y, signal Φ j y = r j (e y j))
    (hpacket : ∀ (σ : K →+* ℂ) j z, ‖σ (r j z)‖ ≤ S σ j / 2)
    (hprior : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i j,
      W.HasTapMod c (H i) k (fun l z => signal Φ j (x l z)))
    (hin : Function.Injective o)
    (h : Option J → ℝ)
    (hstep : ∀ i, H i - d i = ∑ b, if atBlock I n o b i then h b else 0)
    (hwidth : ∀ σ j, R * (Fintype.card (I ⊕ Coordinates n J) * (G*k)) ≤ S σ j) :
    (V ⊔ univ.sup (serialRead L c M o Φ H)).cost - V.cost ≤
      scale L.U c.J ((∑ b, h b *
        ((∑ σ, (stepLog M o S b σ + blockSize n b * (Real.log 2 + 7 - Real.log k))) -
          pureBeta m N o (coeRows M) q b)) - ∑ i, ∑ u, δ i u * Real.log (Nat.card (F u))) := by
  obtain ⟨μ,horth,hσ⟩ := product_inputs (signal Φ) e r hr S hpacket
  refine block_sweep m L c s hw M o q Φ F N hn hκ hband hb hM hp hq hu
    d H hd hH hmono δ hδ f y hy hy' V (serial_typed M o Φ ha) hk hf hbase hm ?_ haux hk0
    hG hnoise μ S hS horth hσ ?_ hin h hstep hwidth
  · intro W x hx τ e j _
    exact hx.assigns.typed (.of_forall fun _ => ha (.inl j))
  exact fun W x hx i => serial_tap M o Φ (hprior W x hx i) i

end
end Erdos137.Scalar.Frame.Polar
