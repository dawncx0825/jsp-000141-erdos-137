import UpPolarSpread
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


open Cold
variable {X σ : Type} [Finite X] [Nonempty X] {A₀ : Env X} [Fintype σ] [Nonempty σ]
  {P₁ P₂ : σ → Read L.series (fun _ => A₀.prod A)}
set_option maxHeartbeats 2000000 in
theorem priced_sweep (hn : 1 ≤ N)
    {b : Budget v.resPrime} {P₀ : Prism v.resPrime K}
    (T : Jets.Frame L.series P₀ b) (hT : Ready T)
    (hs' : ∀ k ∈ R.U, R.shift k ≤ b.shifts) (hN : 2*N ≤ b.n)

    (h : Sound M R N v B)
    (d H : Word m → ℝ) (hd : ∀ i, 0 ≤ d i) (hH : ∀ i, d i ≤ H i) (hmono : Antitone H)
    (C : ∀ i, Chart b κ R.envelope (H i))
    (f : ∀ i, 𝓞 K →+ F i) (y : (ModO K (v.resPrime.val^N) × (∀ i, F i)) → 𝓞 K)
    (hy : ∀ x, modO _ (y x) = x.1) (hy' : ∀ x i, f i (y x) = x.2 i)
    (V : Read L.series (fun _ => A))
    (ha : ∀ i, A.Typed c.J (datum Φ i))
    {k : ℕ} (hk : k.Coprime v.resPrime.val) (hf : k.Coprime (Nat.card (∀ i, F i)))
    (hbase : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, W.HasTapMod c (d i) 0 (fun l z => wordForm M Φ i (x l z)))
    (hm : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i, ∀ u ∈ R.U, ∀ a ∈ R.slots u,
      ∀ l, 0 < R.q u a l →
      ∀ j : Word m, j (R.pos u) = l →
      Cold.Emits L W (R.τ u a) c.J (Cold.physical v.resPrime (R.shift u) (R.D u a))
        (R.q u a l) (H i) (fun t w => datum Φ j (x t w)))
    {γ : Type} [Fintype γ] (A' : γ × Fin n ≃ Word m)
    (U : Finset β) {top : ℝ} (C₀ : Chart b κ R.envelope top)
    (hU : U ⊆ R.U) (h0 : ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ i, R.q k a i = 0)
    (X₁ Y₁ : ℝ) (t : ℝ)
    (ht : ∀ i, H i = d i + t)
    (hjet : ∀ g, ∃ Δ : Fin n → β → α → ℕ → ℝ,
      (∀ i, ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ z, 0 ≤ Δ i k a z ∧ d (A' (g,i)) + Δ i k a z ≤ H (A' (g,i))) ∧
      (∑ i, ∑ k ∈ U, gain (R.D k) (R.slots k) N (Δ i k)) = X₁ ∧
      ∀ i, ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ z, jetOk M R L c Φ T C₀ d H V P₁ P₂ (A' (g,i)) k a z (Δ i k a z))
    (hgate : ∀ g, ∃ δ : Fin n → ξ → ℝ,
      (∀ i u, 0 ≤ δ i u ∧ d (A' (g,i)) + δ i u ≤ H (A' (g,i))) ∧
      (∑ i, ∑ u, δ i u * Real.log (Nat.card (F u))) = Y₁ ∧
      ∀ i u, gateOk M L c Φ F d H V f P₁ P₂ (A' (g,i)) u (δ i u))
    (hk0 : 0 < k)
    {G : ℝ} (hG : 1 ≤ G) (hnoise : ∀ (σ : K →+* ℂ) z, ‖σ (y z)‖ ≤ G)
    (r : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)
    (hr : ∀ σ, 0 < r σ) (hS : ∀ σ i a, 0 < S σ i a)
    {D : Word m → Type} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    (E : Y ≃ ∀ j, D j) (z : ∀ j, D j → 𝓞 K) (hz : ∀ j x, datum Φ j x = z j (E x j))
    (hsize : ∀ (σ : K →+* ℂ) j t, ‖σ (z j t)‖ ≤ size r S σ j / 2)
    (hwide : ∀ σ j, G*k ≤ size r (lengthAt M S) σ j)
    (hprior : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, ∀ j, W.HasTapMod c (H i) k (fun l w => datum Φ j (x l w))) :
    Pool P₁ P₂ V (fun Z => (Z ⊔ univ.sup (taps M L c Φ H)).cost - Z.cost ≤
      scale L.U c.J (t * (∑ i, nominal M R N r S k i) - Fintype.card γ * (X₁+Y₁))) := by
  obtain ⟨Δ,δ,hδ,hΔ,hzero,hex,haux,htot⟩ :=
    spread_lanes M R N L c Φ F T C₀ d H V f A' U hU h0 hH X₁ Y₁
      (nominal M R N r S k) t ht hjet hgate
  rw [← htot]
  exact pooled_sweep M R N L c Φ F hn T hT hs' hN h d H hd hH hmono C δ hδ f y hy hy' V ha
    hk hf hbase hm Δ hΔ hzero hex haux hk0 hG hnoise r S hr hS E z hz hsize hwide hprior

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.priced_sweep
