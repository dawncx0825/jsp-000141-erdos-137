import UpPolarTotal
import UpPolarCost
import UpTensorOrder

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
theorem pooled_sweep (hn : 1 ≤ N)
    {b : Budget v.resPrime} {P₀ : Prism v.resPrime K}
    (T : Jets.Frame L.series P₀ b) (hT : Ready T)
    (hs' : ∀ k ∈ R.U, R.shift k ≤ b.shifts) (hN : 2*N ≤ b.n)

    (h : Sound M R N v B)
    (d H : Word m → ℝ) (hd : ∀ i, 0 ≤ d i) (hH : ∀ i, d i ≤ H i) (hmono : Antitone H)
    (C : ∀ i, Chart b κ R.envelope (H i))
    (δ : Word m → ξ → ℝ) (hδ : ∀ i a, 0 ≤ δ i a ∧ d i + δ i a ≤ H i)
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
    (Δ : Word m → β → α → ℕ → ℝ)
    (hΔ : ∀ i, ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ j < N, 0 ≤ Δ i k a j ∧ d i + Δ i k a j ≤ H i)
    (hzero : ∀ i, ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ j < N,
      j < ⌊pivotSum (M (R.pos k)) (selectors K (R.q k a)) N (i (R.pos k))⌋₊ → Δ i k a j = 0)
    (hex : ∀ i, ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ j ∈ range N, Δ i k a j ≠ 0 →
      Pool P₁ P₂ V (fun Z => ∀ W : World L.series, ∀ x, W.Sees Z x →
        (∀ z < i, W.HasTapMod c (H i) 0 (fun l w => wordForm M Φ z (x l w))) →
        actual T W c (R.shift k,emb v (R.τ k a)) ((C i).rect (R.D k a) (d i+Δ i k a j))
          (j+1) (fun l z => wordForm M Φ i (x l z))))
    (haux : ∀ i u, δ i u ≠ 0 → Pool P₁ P₂ V (fun Z => ∀ W : World L.series, ∀ x, W.Sees Z x →
      (∀ j < i, W.HasTapMod c (H i) 0 (fun l z => wordForm M Φ j (x l z))) →
      W.Has (gate L.series c (d i+δ i u) (F u))
        (fun l z => f u (wordForm M Φ i (x l z)))))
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
      scale L.U c.J (∑ i, ((H i-d i) * nominal M R N r S k i -
        (∑ k ∈ R.U, Cold.gain (R.D k) (R.slots k) N (Δ i k)) - ∑ u, δ i u * Real.log (Nat.card (F u))))) := by
  have hj := Pool.all fun i => Pool.each (S:=R.U) fun k hk' =>
    Pool.each (S:=R.slots k) fun a ha' => Pool.each (S:=range N) fun j hj' =>
      Pool.guard (hex i k hk' a ha' j hj')
  have hu := Pool.all fun i => Pool.all fun u => Pool.guard (haux i u)
  refine (hj.both hu).imp fun Z hZ hh => ?_
  refine layer_sweep M R N L c Φ F hn T hT hs' hN h d H hd hH hmono C δ hδ f y hy hy' Z ha hk hf
    (fun W x hx => hbase W x (hx.mono hZ)) (fun W x hx => hm W x (hx.mono hZ))
    Δ hΔ hzero ?_ ?_ hk0 hG hnoise r S hr hS E z hz hsize hwide
    (fun W x hx => hprior W x (hx.mono hZ))
  · exact fun W x hx i hp u hu' a ha' j hj' hn' =>
      hh.1 i u hu' a ha' j (mem_range.mpr hj') hn' W x hx hp
  intro W x hx i hp
  exact gate_supply F (δ i) f (hbase W x (hx.mono hZ) i) (hd i) (fun u => (hδ i u).1)
    fun u hu' => hh.2 i u hu' W x hx hp

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.pooled_sweep
