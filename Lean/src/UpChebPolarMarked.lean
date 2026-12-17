import UpPolarCommon
import UpChebPolarEmit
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

  {b : ℕ} (c : Fin b → Cut)
  (Φ : Fin b → ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (ha : ∀ u i, A.Typed (c u).J (datum (Φ u) i))
open WindowPrice Profile
variable (T : Test K A) (W₀ : WindowPrice.System K)




variable [Nonempty (Word m)] {X σ : Type} [Finite X] [Nonempty X]
    {A₀ : Env X} [Fintype σ] [Nonempty σ]
    (F F₂ : σ → Test K (A₀.prod A)) (D : σ → Test K A₀)
    (d H : Word m → ℝ) (ω : ℝ)

local notation "V₀" => pack M c Φ ha T d
local notation "V₁" => pack M c Φ ha T H


variable {κ : ℝ} (L : ScaledModel v κ) {γ : Type} [Fintype γ]
    (E : γ × Fin n ≃ Word m) (o : γ → ℝ) (r : ℕ → ℝ)
    (G : Fin b × γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
open Erdos137.Scalar.Frame.Clear

variable (U : Finset β) (l : β → σ) (q : β → α → Fin n → ℕ)
    (M₁ Q₁ : σ → Matrix (Fin n) (Fin n) (𝓞 K))
    (X₀ : σ → Fin b × γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
    (T₀ : σ → Test K A₀) (ρ : σ × Fin n → FinPlace K) {top : ℝ}

set_option maxHeartbeats 4200000 in
theorem marked_sweep
    (hω : ∀ u, (c u).J.mass = ω) (ht₀ : T.Pure)
    (hf₀ : ∀ i, (F i).Pure) (hr₀ : ∀ i, (F₂ i).Pure) (hd₁ : ∀ i, (D i).Pure)
    (he : ∀ u g i, G (u,g) (basis i) = wordForm M (Φ u) (E (g,i)))
    (hAnti : ∀ g, StrictAnti fun i => E (g,i))
    (hd₀ : ∀ g, DepthRange (o g) top r)
    (hmid : ∀ g i, d (E (g,i)) = mid (o g) r)
    (ht : ∀ g i, H (E (g,i)) = mid (o g) r + (Fintype.card σ:ℝ)⁻¹ * (r 0/2))

    (hn : 1 ≤ N) (htop : 0 ≤ top) (hmax : ∀ i, H i ≤ top)
    (h : Sound M R N v B)
    (hd : ∀ i, 0 ≤ d i) (hH : ∀ i, d i ≤ H i) (hmono : Antitone H)
    {k : ℕ} (hk : k.Coprime v.resPrime.val)
    (hU : U ⊆ R.U) (h0 : ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ i, R.q k a i = 0)
    (hv : Function.Injective (fun i => (ρ i).resPrime.val))
    (he₁ : ∀ i, (ρ i).e = 1) (hf : ∀ i, (ρ i).f = 1)
    (hQ : ∀ g i, Q₁ g i i = ((ρ (g,i)).resPrime.val : 𝓞 K))
    (hρ : ∀ i, v.resPrime.val.Coprime (ρ i).resPrime.val)
    (hkρ : ∀ i, k.Coprime (ρ i).resPrime.val)
    (hM : ∀ g, IsUnit (M₁ g))
    {G₀ : ℝ} (hG₀ : 1 ≤ G₀)
    (hu : ∀ g i (v : K →ₐ[ℚ] ℂ) j, ‖v ((Q₁ g*M₁ g) i j:K)‖ ≤ G₀)
    (hB : (2*G₀)^(3^n*Module.finrank ℚ K) < v.resPrime.val)
    (hq : ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ i, q k a i ≤ N)
    (hk0 : 0 < k)
    {G₁ : ℝ} (hG₁ : 1 ≤ G₁) (hnoise : ModO.repConstant (RingOfIntegers.basis K) *
      (v.resPrime.val^N * orbitMod ρ : ℕ) ≤ G₁)
    (r₁ : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)
    (hr : ∀ σ, 0 < r₁ σ) (hS : ∀ σ i a, 0 < S σ i a)
    {D₁ : Word m → Type} [∀ j, Fintype (D₁ j)] [∀ j, Nonempty (D₁ j)]
    (E₁ : Fin b → Y ≃ ∀ j, D₁ j) (z : Fin b → ∀ j, D₁ j → 𝓞 K) (hz : ∀ w j x, datum (Φ w) j x = z w j (E₁ w x j))
    (hsize : ∀ w (σ : K →+* ℂ) j t, ‖σ (z w j t)‖ ≤ size r₁ S σ j / 2)
    (hwide : ∀ σ j, G₁*k ≤ size r₁ (lengthAt M S) σ j)
    (hw : ∀ κ > 0, ∀ L : ScaledModel v κ,
      (∀ i, (D i).read L = (T₀ i).read L ⊔
        tapsAt L.series A₀ (fun j : Fin b × γ => c j.1) (X₀ i) (fun j => mid (o j.2) r)) ∧
      RowSet M₁ Q₁ (fun j : Fin b × γ => o j.2) r (fun j : Fin b × γ => c j.1) X₀ G
        (fun i => (F i).read L) (fun i => (F₂ i).read L) ((V₀).read L)
        (fun i => ((T₀ i).read L).left (fun _ => A) ⊔ (T.read L).right (fun _ => A₀)) top ∧
      ∀ w : Fin b,
      (∀ W : World L.series, ∀ x, W.Sees (T.read L) x →
        ∀ i, ∀ j, W.HasTapMod (c w) (H i) k (fun l t => datum (Φ w) j (x l t))) ∧
      (∀ W : World L.series, ∀ x, W.Sees (T.read L) x → ∀ i, ∀ u ∈ R.U, ∀ a ∈ R.slots u,
      ∀ l, 0 < R.q u a l →
      ∀ j : Word m, j (R.pos u) = l →
      Cold.Emits L W (R.τ u a) (c w).J (Cold.physical v.resPrime (R.shift u) (R.D u a))
        (R.q u a l) (H i) (fun t z => datum (Φ w) j (x t z))) ∧
      ∀ g, ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ W : World L.series, ∀ x, W.Sees ((F (l k)).read L) x →
      ∀ i, 0 < q k a i →
        Cold.Emits L W (R.τ k a) (c w).J (Cold.physical v.resPrime (R.shift k) (R.D k a))
          (q k a i) (o g+r 0) (fun t z => X₀ (l k) (w,g) (basis i) (x t z).1)) :
    W₀.C.cost V₁ - (b:ℝ) * (ω * (((Fintype.card σ:ℝ)⁻¹ * (r 0/2)) *
      (∑ i, nominal M R N r₁ S k i) - Fintype.card γ * (jetPay R N U l q M₁ r + residuePay r ρ))) ≤
      ∑ i, (Fintype.card σ:ℝ)⁻¹ *
        (1/2 * W₀.C.cost (F i) + 1/2 * W₀.C.cost (F₂ i) - W₀.C.cost (D i)) := by
  refine batch_lower (v:=v) M c Φ ha T W₀ F F₂ D d H ω _ hω ht₀ hf₀ hr₀ hd₁ ?_
  intro κ hκ L
  obtain ⟨hx,hs,hw'⟩ := hw κ hκ L
  refine ⟨common_paired M c Φ ha T F F₂ D d L E o r G M₁ Q₁ X₀ T₀ he hmid hx hs,?_⟩
  intro w
  obtain ⟨hprior,hm,hactive⟩ := hw' w
  exact emitted_sweep M R N L (c w) (Φ w) ((V₀).read L) E d H U l q M₁ Q₁ o r
    (fun i g => X₀ i (w,g)) (fun g => G (w,g)) ρ
    (fun g i => hs.tested i (w,g)) (he w) hAnti hd₀ hmid ht hn hκ htop hmax h hd hH hmono (ha w) hk
    (fun _ _ hV i => (pack_sees M c Φ ha T L d hV).2 w i)
    (fun W x hV => hm W x (pack_sees M c Φ ha T L d hV).1) hU h0 hv he₁ hf hQ hρ hkρ
    hs.invert hM hG₀ hu hB hq hactive hk0 hG₁ hnoise r₁ S hr hS (E₁ w) (z w) (hz w) (hsize w) hwide
    (fun W x hV => hprior W x (pack_sees M c Φ ha T L d hV).1)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.marked_sweep
