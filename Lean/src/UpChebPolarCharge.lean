import UpChebPolarActual
import UpPolarPriced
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
open Cold
variable {X σ : Type} [Finite X] [Nonempty X] {A₀ : Env X} [Fintype σ] [Nonempty σ]
  {P₁ P₂ : σ → Read L.series (fun _ => A₀.prod A)}

open Erdos137.Scalar.Frame.Clear
variable (V : Read L.series (fun _ => A))
    {γ : Type} [Fintype γ] (A' : γ × Fin n ≃ Word m)
    (d H : Word m → ℝ)
    (U : Finset β) (l : β → σ) (q : β → α → Fin n → ℕ)
    (M₁ Q₁ : σ → Matrix (Fin n) (Fin n) (𝓞 K))
    (o : γ → ℝ) (r : ℕ → ℝ)
    (X₀ : σ → γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
    (Y₀ : γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
    (ρ : σ × Fin n → FinPlace K) {top : ℝ}

variable (htest : ∀ g s, Tested (X₀ s g) (Y₀ g) (M₁ s) (Q₁ s) (P₁ s) (P₂ s) V c (o g) r)
    (he : ∀ g i, Y₀ g (basis i) = wordForm M Φ (A' (g,i)))
    (hAnti : ∀ g, StrictAnti fun i => A' (g,i))
    (hd₀ : ∀ g, DepthRange (o g) top r)
    (hmid : ∀ g i, d (A' (g,i)) = mid (o g) r)
    (ht : ∀ g i, H (A' (g,i)) = mid (o g) r + (Fintype.card σ:ℝ)⁻¹ * (r 0/2))

include htest he hAnti hd₀ hmid ht in

set_option maxHeartbeats 3600000 in
theorem charge_sweep (hn : 1 ≤ N)
    {b : Budget v.resPrime} {P₀ : Prism v.resPrime K}
    (T : Jets.Frame L.series P₀ b) (hT : Ready T)
    (hs' : ∀ k ∈ R.U, R.shift k ≤ b.shifts) (hN : 2*N ≤ b.n)

    (h : Sound M R N v B)
    (hd : ∀ i, 0 ≤ d i) (hH : ∀ i, d i ≤ H i) (hmono : Antitone H)
    (C : ∀ i, Chart b κ R.envelope (H i))
    (ha : ∀ i, A.Typed c.J (datum Φ i))
    {k : ℕ} (hk : k.Coprime v.resPrime.val)
    (hbase : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, W.HasTapMod c (d i) 0 (fun l z => wordForm M Φ i (x l z)))
    (hm : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i, ∀ u ∈ R.U, ∀ a ∈ R.slots u,
      ∀ l, 0 < R.q u a l →
      ∀ j : Word m, j (R.pos u) = l →
      Cold.Emits L W (R.τ u a) c.J (Cold.physical v.resPrime (R.shift u) (R.D u a))
        (R.q u a l) (H i) (fun t w => datum Φ j (x t w)))
    (C₀ : Chart b κ R.envelope top)
    (hU : U ⊆ R.U) (h0 : ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ i, R.q k a i = 0)
    (hv : Function.Injective (fun i => (ρ i).resPrime.val))
    (he₁ : ∀ i, (ρ i).e = 1) (hf : ∀ i, (ρ i).f = 1)
    (hQ : ∀ g i, Q₁ g i i = ((ρ (g,i)).resPrime.val : 𝓞 K))
    (hρ : ∀ i, v.resPrime.val.Coprime (ρ i).resPrime.val)
    (hkρ : ∀ i, k.Coprime (ρ i).resPrime.val)
    (hdet : ∀ g, (Q₁ g).det ≠ 0) (hM : ∀ g, IsUnit (M₁ g))
    {G₀ : ℝ} (hG₀ : 1 ≤ G₀)
    (hu : ∀ g i (v : K →ₐ[ℚ] ℂ) j, ‖v ((Q₁ g*M₁ g) i j:K)‖ ≤ G₀)
    (hB : (2*G₀)^(3^n*Module.finrank ℚ K) < v.resPrime.val)
    (hactive : ∀ g, ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ W : World L.series, ∀ x, W.Sees (P₁ (l k)) x →
      ∀ i, 0 < q k a i → 2*q k a i ≤ b.n ∧
        actual T W c (R.shift k,emb v (R.τ k a)) (C₀.rect (R.D k a) (o g+r 0))
          (q k a i) (fun t z => X₀ (l k) g (basis i) (x t z).1))
    (hk0 : 0 < k)
    {G : ℝ} (hG : 1 ≤ G) (hnoise : ModO.repConstant (RingOfIntegers.basis K) *
      (v.resPrime.val^N * orbitMod ρ : ℕ) ≤ G)
    (r₁ : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)
    (hr : ∀ σ, 0 < r₁ σ) (hS : ∀ σ i a, 0 < S σ i a)
    {D : Word m → Type} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    (E : Y ≃ ∀ j, D j) (z : ∀ j, D j → 𝓞 K) (hz : ∀ j x, datum Φ j x = z j (E x j))
    (hsize : ∀ (σ : K →+* ℂ) j t, ‖σ (z j t)‖ ≤ size r₁ S σ j / 2)
    (hwide : ∀ σ j, G*k ≤ size r₁ (lengthAt M S) σ j)
    (hprior : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, ∀ j, W.HasTapMod c (H i) k (fun l w => datum Φ j (x l w))) :
    Pool P₁ P₂ V (fun Z => (Z ⊔ univ.sup (taps M L c Φ H)).cost - Z.cost ≤
      scale L.U c.J (((Fintype.card σ:ℝ)⁻¹ * (r 0/2)) * (∑ i, nominal M R N r₁ S k i) - Fintype.card γ * (jetPay R N U l q M₁ r + residuePay r ρ))) := by
  obtain ⟨y,hy,hy',hbound⟩ := orbit_lift ρ hv he₁ hf
    (pow_pos v.resPrime.property.pos N) (fun i => (hρ i).pow_left N)
  have hshift (i) : H i = d i + (Fintype.card σ:ℝ)⁻¹ * (r 0/2) := by
    obtain ⟨⟨g,j⟩,rfl⟩ := A'.surjective i
    rw [ht,hmid]
  have hj := all_jets M R N L c Φ V A' d H U l q M₁ Q₁ o r X₀ Y₀
    htest he hAnti hd₀ hmid ht T C₀ hU (fun i hi => hs' i (hU hi)) hdet hM hG₀ hu hB hactive
  have hg := all_gates M L c Φ V A' d H M₁ Q₁ o r X₀ Y₀ ρ
    htest he hAnti hd₀ hmid ht hv hf hQ
  exact priced_sweep M R N L c Φ (orbitField ρ) hn T hT hs' hN h d H hd hH hmono C
    (fun u => (orbitMap ρ u).toAddMonoidHom) y hy hy' V ha hk (orbit_avoids ρ hf hkρ)
    hbase hm A' U C₀ hU h0 _ _ _ hshift hj hg hk0 hG (fun σ z => (hbound σ z).trans hnoise)
    r₁ S hr hS E z hz hsize hwide hprior

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.charge_sweep

