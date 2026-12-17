import UpChebPolarGroup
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

def jetPay :=
  ∑ i, ∑ k ∈ U, ∑ a ∈ R.slots k, bonus σ r 0 i *
    pivotSum (M₁ (l k)) (selectors K (q k a)) N i * (R.D k a).len

def residuePay :=
  ∑ g, ∑ i, bonus σ r 0 i * (Module.finrank ℚ K * Real.log (ρ (g,i)).resPrime.val)

variable (htest : ∀ g s, Tested (X₀ s g) (Y₀ g) (M₁ s) (Q₁ s) (P₁ s) (P₂ s) V c (o g) r)
    (he : ∀ g i, Y₀ g (basis i) = wordForm M Φ (A' (g,i)))
    (hmono : ∀ g, StrictAnti fun i => A' (g,i))
    (hd : ∀ g, DepthRange (o g) top r)
    (hmid : ∀ g i, d (A' (g,i)) = mid (o g) r)
    (ht : ∀ g i, H (A' (g,i)) = mid (o g) r + (Fintype.card σ:ℝ)⁻¹ * (r 0/2))

include htest he hmono hd hmid ht in

set_option maxHeartbeats 1600000 in
theorem all_gates
    (hv : Function.Injective (fun i => (ρ i).resPrime.val))
    (hf : ∀ i, (ρ i).f = 1)
    (hQ : ∀ g i, Q₁ g i i = ((ρ (g,i)).resPrime.val : 𝓞 K)) :
    ∀ g, ∃ δ : Fin n → (σ × Fin n) × Gal(K/ℚ) → ℝ,
      (∀ i u, 0 ≤ δ i u ∧ d (A' (g,i)) + δ i u ≤ H (A' (g,i))) ∧
      (∑ i, ∑ u, δ i u * Real.log (Nat.card (orbitField ρ u))) = residuePay r ρ ∧
      ∀ i u, gateOk M L c Φ (orbitField ρ) d H V (fun u => (orbitMap ρ u).toAddMonoidHom) P₁ P₂ (A' (g,i)) u (δ i u) := by
  intro g
  have h := gate_group (htest g) (wordForm M Φ) (fun i => A' (g,i)) (hmono g)
    (he g) ρ (hd g) le_rfl hv hf hQ
  simp only [gateOk,ht,hmid,residuePay]
  exact h

include htest he hmono hd hmid ht in
set_option maxHeartbeats 2200000 in
theorem all_jets
    {b : Budget v.resPrime} {P₀ : Prism v.resPrime K}
    (T : Jets.Frame L.series P₀ b) (C₀ : Chart b κ R.envelope top)
    (hU : U ⊆ R.U) (hs : ∀ k ∈ U, R.shift k ≤ b.shifts)
    (ha : ∀ g, (Q₁ g).det ≠ 0) (hM : ∀ g, IsUnit (M₁ g))
    {G : ℝ} (hG : 1 ≤ G)
    (hu : ∀ g i (v : K →ₐ[ℚ] ℂ) j, ‖v ((Q₁ g*M₁ g) i j:K)‖ ≤ G)
    (hB : (2*G)^(3^n*Module.finrank ℚ K) < v.resPrime.val)
    (hm : ∀ g, ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ W : World L.series, ∀ x, W.Sees (P₁ (l k)) x →
      ∀ i, 0 < q k a i → 2*q k a i ≤ b.n ∧
        actual T W c (R.shift k,emb v (R.τ k a)) (C₀.rect (R.D k a) (o g+r 0))
          (q k a i) (fun t z => X₀ (l k) g (basis i) (x t z).1)) :
    ∀ g, ∃ Δ : Fin n → β → α → ℕ → ℝ,
      (∀ i, ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ z, 0 ≤ Δ i k a z ∧ d (A' (g,i)) + Δ i k a z ≤ H (A' (g,i))) ∧
      (∑ i, ∑ k ∈ U, gain (R.D k) (R.slots k) N (Δ i k)) = jetPay R N U l q M₁ r ∧
      ∀ i, ∀ k ∈ U, ∀ a ∈ R.slots k, ∀ z, jetOk M R L c Φ T C₀ d H V P₁ P₂ (A' (g,i)) k a z (Δ i k a z) := by
  intro g
  have h := jet_group T C₀ (htest g) (wordForm M Φ) (fun i => A' (g,i)) (hmono g)
    (he g) U R.slots R.D (fun k a => (R.shift k,emb v (R.τ k a))) q l
    (hd g) le_rfl
    (fun k hk a ha => (R.inside k (hU hk) a ha).trans (R.bound k (hU hk)))
    (fun k hk _ _ => hs k hk) N ha hM hG hu hB (hm g)
  simpa only [jetOk,ht,hmid,jetPay] using h

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.all_gates
#print axioms Erdos137.Calibration.all_jets

