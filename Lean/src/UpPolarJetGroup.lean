import UpPolarAllJets
import UpPolarTally
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b)
  {X : Type} [Finite X] [Nonempty X] {A₀ : Env X}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}
  {κ H : ℝ} {B D : Band} (C : Chart b κ B H)
  {t d e m : ℝ}


open Erdos137.Scalar.Frame.Clear
variable {n : ℕ} {o : ℝ} {r : ℕ → ℝ} {k : ℕ} {i : Fin n}
  {J : Fin n → Fin n → 𝓞 K} {a : Fin n → 𝓞 K}
  {σ : Type} [Fintype σ] [Nonempty σ] {u₀ : σ} {F R : σ → Read L (fun _ => A₀.prod A)} {V : Read L (fun _ => A)}


variable [IsGalois ℚ K]
  {Φ : σ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K)}
  {Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K)}
  {M R₀ : σ → Matrix (Fin n) (Fin n) (𝓞 K)}
  (h : ∀ l, Tested (Φ l) Ψ (M l) (R₀ l) (F l) (R l) V c o r)
  {I : Type} [PartialOrder I] (f : I → Y → 𝓞 K) (j : Fin n → I)
  (hj : StrictAnti j) (he : ∀ i, Ψ (basis i) = f (j i))

variable {α β : Type} (U : Finset β) (S : β → Finset α)
  (D : β → α → Band) (s : β → α → Jets.Slot p K)
  (q : β → α → Fin n → ℕ) (l : β → σ)

include h hj he in
set_option maxHeartbeats 1200000 in
theorem jet_group (hd : DepthRange o H r)
    (ht : mid o r + (Fintype.card σ:ℝ)⁻¹ * (r 0/2) ≤ t)
    (hD : ∀ k ∈ U, ∀ a ∈ S k, D k a ≤ B)
    (hs : ∀ k ∈ U, ∀ a ∈ S k, (s k a).1 ≤ b.shifts) (N : ℕ)
    (ha : ∀ g, (R₀ g).det ≠ 0) (hM : ∀ g, IsUnit (M g))
    {G : ℝ} (hG : 1 ≤ G)
    (hu : ∀ g i (v : K →ₐ[ℚ] ℂ) j, ‖v ((R₀ g*M g) i j:K)‖ ≤ G)
    (hB : (2*G)^(3^n*Module.finrank ℚ K) < p.val)
    (hm : ∀ k ∈ U, ∀ a ∈ S k, ∀ W : World L, ∀ x, W.Sees (F (l k)) x →
      ∀ i, 0 < q k a i → 2*q k a i ≤ b.n ∧
       actual T W c (s k a) (C.rect (D k a) (o+r 0)) (q k a i)
         (fun t z => Φ (l k) (basis i) (x t z).1)) :
    ∃ Δ : Fin n → β → α → ℕ → ℝ,
      (∀ i, ∀ k ∈ U, ∀ a ∈ S k, ∀ z, 0 ≤ Δ i k a z ∧ mid o r + Δ i k a z ≤ t) ∧
      (∑ i, ∑ k ∈ U, Cold.gain (D k) (S k) N (Δ i k)) =
      (∑ i, ∑ k ∈ U, ∑ a ∈ S k, bonus σ r 0 i *
        pivotSum (M (l k)) (selectors K (q k a)) N i * (D k a).len) ∧
      ∀ i, ∀ k ∈ U, ∀ a ∈ S k, ∀ z, Pool F R V (fun Z => ∀ W : World L, ∀ x, W.Sees Z x →
        (∀ m < j i, W.HasTapMod c t 0 (fun l w => f m (x l w))) →
        actual T W c (s k a) (C.rect (D k a) (mid o r + Δ i k a z)) (z+1)
          (fun l w => f (j i) (x l w))) := by
  choose! Δ hδ hp hw using fun k hk a ha' =>
    (h (l k)).jet_all T C f j hj he hd ht (hD k hk a ha') (s k a) (hs k hk a ha')
      (q k a) N (ha _) (hM _) hG (hu _) hB (hm k hk a ha')
  refine ⟨fun i k a z => Δ k a i z,fun i k hk a ha' => hδ k hk a ha' i,?_,
    fun i k hk a ha' => hw k hk a ha' i⟩
  exact collect_rows U S D _ (fun k a i =>
    bonus σ r 0 i * pivotSum (M (l k)) (selectors K (q k a)) N i) hp

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.jet_group
