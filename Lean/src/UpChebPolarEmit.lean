import UpChebPolarCharge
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
theorem emitted_sweep (hn : 1 ≤ N)
    (hκ : 0 < κ) (htop : 0 ≤ top) (hmax : ∀ i, H i ≤ top)
    (h : Sound M R N v B)
    (hd : ∀ i, 0 ≤ d i) (hH : ∀ i, d i ≤ H i) (hmono : Antitone H)
    (ha : ∀ i, A.Typed c.J (datum Φ i))
    {k : ℕ} (hk : k.Coprime v.resPrime.val)
    (hbase : ∀ W : World L.series, ∀ x, W.Sees V x →
      ∀ i, W.HasTapMod c (d i) 0 (fun l z => wordForm M Φ i (x l z)))
    (hm : ∀ W : World L.series, ∀ x, W.Sees V x → ∀ i, ∀ u ∈ R.U, ∀ a ∈ R.slots u,
      ∀ l, 0 < R.q u a l →
      ∀ j : Word m, j (R.pos u) = l →
      Cold.Emits L W (R.τ u a) c.J (Cold.physical v.resPrime (R.shift u) (R.D u a))
        (R.q u a l) (H i) (fun t w => datum Φ j (x t w)))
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
    (hq : ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ i, q k a i ≤ N)
    (hactive : ∀ g, ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ W : World L.series, ∀ x, W.Sees (P₁ (l k)) x →
      ∀ i, 0 < q k a i →
        Cold.Emits L W (R.τ k a) c.J (Cold.physical v.resPrime (R.shift k) (R.D k a))
          (q k a i) (o g+r 0) (fun t z => X₀ (l k) g (basis i) (x t z).1))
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
  obtain ⟨P₀,hP⟩ := Jets.lower K (Jets.prisms K) v
  obtain ⟨b,T,hT,hb,hs,hN⟩ := Jets.available hP L hκ (need κ R.envelope top)
    (R.U.sup R.shift) (2*N)
  have C₀ : Chart b κ R.envelope top := ⟨hκ,h.short,htop,hb⟩
  have C (i) : Chart b κ R.envelope (H i) := by
    refine ⟨hκ,h.short,(hd i).trans (hH i),le_trans ?_ hb⟩
    exact mul_le_mul_of_nonneg_left (hmax i) (mul_nonneg (inv_nonneg.mpr hκ.le) R.envelope.hi_pos.le)
  have hs' : ∀ k ∈ R.U, R.shift k ≤ b.shifts := fun _ hu => (le_sup hu).trans hs
  refine charge_sweep M R N L c Φ V A' d H U l q M₁ Q₁ o r X₀ Y₀ ρ
    htest he hAnti hd₀ hmid ht hn T hT hs' hN h hd hH hmono C ha hk hbase hm C₀ hU h0 hv
    he₁ hf hQ hρ hkρ hdet hM hG₀ hu hB ?_ hk0 hG hnoise r₁ S hr hS E z hz hsize hwide hprior
  intro g u hu' a ha' W x hx i hi
  have hj := (Nat.mul_le_mul_left 2 (hq u hu' a ha' i)).trans hN
  have ht' : (A₀.prod A).Typed c.J (fun z => X₀ (l u) g (basis i) z.1) :=
    fun _ _ hh => (htest g (l u)).original _ hh.1
  exact ⟨hj,Cold.Emits.realizes hT C₀ (hs' u (hU hu')) ((hd₀ g).go 0).1 hj
    (hactive g u hu' a ha' W x hx i hi) (hx.assigns.typed (.of_forall fun _ => ht'))
    (hx.assigns.zero.map (fun _ z => X₀ (l u) g (basis i) z.1))⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.emitted_sweep
