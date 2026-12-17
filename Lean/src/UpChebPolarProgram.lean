import UpChebPolarNormalized
import UpPolarPrograms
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

variable (hx : ∀ s (i : Fin b × γ) a, A₀.Typed (c i.1).J (X₀ s i a))
  (hy : ∀ (i : Fin b × γ) a, A.Typed (c i.1).J (G i a))


set_option maxHeartbeats 800000 in
theorem program_sweep [Nonempty γ] [∀ i, Nonempty (Fin (m i))]
    (hb : 0 < b) (hw₀ : 0 < ω)
    (hω : ∀ u, (c u).J.mass = ω) (ht₀ : T.Pure)
    (hp : ∀ s, (T₀ s).Pure) (hl : ∀ s, (Q₁ s).IsLowerTriangular) (hi : ∀ s, (Q₁ s).det ≠ 0)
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
      ∀ w : Fin b,
      (∀ W : World L.series, ∀ x, W.Sees (T.read L) x →
        ∀ i, ∀ j, W.HasTapMod (c w) (H i) k (fun l t => datum (Φ w) j (x l t))) ∧
      (∀ W : World L.series, ∀ x, W.Sees (T.read L) x → ∀ i, ∀ u ∈ R.U, ∀ a ∈ R.slots u,
      ∀ l, 0 < R.q u a l →
      ∀ j : Word m, j (R.pos u) = l →
      Cold.Emits L W (R.τ u a) (c w).J (Cold.physical v.resPrime (R.shift u) (R.D u a))
        (R.q u a l) (H i) (fun t z => datum (Φ w) j (x t z))) ∧
      ∀ g, ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ W : World L.series, ∀ x, W.Sees ((T₀ (l k)).read L) x →
      ∀ i, 0 < q k a i →
        Cold.Emits L W (R.τ k a) (c w).J (Cold.physical v.resPrime (R.shift k) (R.D k a))
          (q k a i) (o g+r 0) (fun t z => X₀ (l k) (w,g) (basis i) (x t z))) :
    W₀.C.cost V₁/(b*ω*Fintype.card γ) -
      ((Fintype.card σ:ℝ)⁻¹ * (r 0/2) * ((∑ j, original R r₁ S k j)/Fintype.card γ) -
        (𝔼 s, extraBill (r 0) (fun i : Fin n => r (i.val+1))
          (jetRate R N U l q M₁ s) (residueRate ρ s))/2 +
        (Fintype.card σ:ℝ)⁻¹ * (r 0/2) * n * overhead K) ≤
      (𝔼 s, W₀.C.cost ((programs (fun j : Fin b × γ => c j.1) (fun j => o j.2) r M₁ Q₁ X₀ G hx hy s).forward (T₀ s) T)/(b*ω*Fintype.card γ))/2 +
      (𝔼 s, W₀.C.cost ((programs (fun j : Fin b × γ => c j.1) (fun j => o j.2) r M₁ Q₁ X₀ G hx hy s).reverse (T₀ s) T)/(b*ω*Fintype.card γ))/2 -
      (𝔼 s, W₀.C.cost ((programs (fun j : Fin b × γ => c j.1) (fun j => o j.2) r M₁ Q₁ X₀ G hx hy s).center (T₀ s))/(b*ω*Fintype.card γ)) := by
  have hp₁ := normalized_sweep (v:=v) (B:=B) (top:=top) M R N c Φ ha T W₀
    (fun s => (programs (fun j : Fin b × γ => c j.1) (fun j => o j.2) r M₁ Q₁ X₀ G hx hy s).forward (T₀ s) T)
    (fun s => (programs (fun j : Fin b × γ => c j.1) (fun j => o j.2) r M₁ Q₁ X₀ G hx hy s).reverse (T₀ s) T)
    (fun s => (programs (fun j : Fin b × γ => c j.1) (fun j => o j.2) r M₁ Q₁ X₀ G hx hy s).center (T₀ s)) d H ω E o r G U l q M₁ Q₁ X₀ T₀ ρ
  have hp₂ := hp₁ hb hw₀ hω ht₀ (fun s => (programs (fun j : Fin b × γ => c j.1) (fun j => o j.2) r M₁ Q₁ X₀ G hx hy s).pure_front (T₀ s) T (hp s) ht₀)
    (fun s => (programs (fun j : Fin b × γ => c j.1) (fun j => o j.2) r M₁ Q₁ X₀ G hx hy s).pure_rear (T₀ s) T (hp s) ht₀) (fun s => (programs (fun j : Fin b × γ => c j.1) (fun j => o j.2) r M₁ Q₁ X₀ G hx hy s).pure_center (T₀ s) (hp s))
  have hp₃ := hp₂ he hAnti hd₀ hmid ht hn htop hmax h hd hH hmono hk hU h0 hv he₁ hf hQ
  have hp₄ := hp₃ hρ hkρ hM hG₀ hu hB hq hk0 hG₁ hnoise r₁ S hr hS E₁ z hz hsize hwide
  refine hp₄ ?_
  intro κ hκ L
  have hrow := program_rows (top:=top) L (fun j : Fin b × γ => c j.1) (fun j => o j.2) r M₁ Q₁ X₀ G
    hx hy T₀ T (fun j => hd₀ j.2) (fun s => ((Matrix.isUnit_iff_isUnit_det _).mp (hM s)).ne_zero) hl hi ((V₀).read L)
    (by rw [common_batch M c Φ ha T d L E o r G he hmid]; exact le_sup_right)
  refine ⟨fun s => (programs (fun j : Fin b × γ => c j.1) (fun j => o j.2) r M₁ Q₁ X₀ G hx hy s).center_read L (T₀ s),hrow,?_⟩
  intro w
  obtain ⟨hprior,hm,hactive⟩ := hw κ hκ L w
  refine ⟨hprior,hm,?_⟩
  intro g k hku a ha' W x hx' i hq'
  have hv' := hx'.mono (le_sup_left.trans (le_sup_left.trans (hrow.front (l k))))
  exact hactive g k hku a ha' W _ (World.sees_left.mp hv').2 i hq'

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.program_sweep
