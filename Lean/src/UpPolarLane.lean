import UpPolarMiddle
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
  (Φ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
  (Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))


variable {I : Type} [PartialOrder I] (f : I → Y → 𝓞 K)
    (j : Fin n → I) (hj : StrictAnti j)
    (he : ∀ i, Ψ (basis i) = f (j i))

include hj he in
theorem jet_to_input (s : Jets.Slot p K) (l : ℕ) (ha : retained i a)
    (hg : A.Typed c.J (Ψ a))
    {z δ : ℝ} (hd : 0 ≤ z + (Fintype.card σ:ℝ)⁻¹*δ)
    (hub : z + (Fintype.card σ:ℝ)⁻¹*δ ≤ t)
    (h : Attached (F u₀) (R u₀) V (fun x => ray T C c D s l A (Ψ a) (z+x*δ))) :
    Pool F R V (fun Z => ∀ W : World L, ∀ x, W.Sees Z x →
      (∀ m < j i, W.HasTapMod c t 0 (fun l w => f m (x l w))) →
      actual T W c s (C.rect D (z+(Fintype.card σ:ℝ)⁻¹*δ)) l
        (fun l w => f (j i) (x l w))) := by
  refine (Pool.jet T C Ψ s l ha hg hd hub h).imp fun Z _ hZ W x hx hp => ?_
  rw [← he]
  refine hZ W x hx fun m hm => ?_
  rw [he]
  exact hp _ (hj hm)

variable {S : Type} [Field S] [Finite S] (ψ : (Fin n → S) →ₗ[S] (Y → S))
  (π : 𝓞 K →+ S)

include hj in
theorem residue_to_input {a : Fin n → S}
    (hs : ∀ i, ψ (Pi.single i 1) = π ∘ f (j i))
    (ha : First i a) (hg : A.Typed c.J (ψ a))
    {z δ : ℝ} (hub : z + (Fintype.card σ:ℝ)⁻¹*δ ≤ t)
    (h : Attached (F u₀) (R u₀) V (fun x => gateRead c L A (ψ a) (z+x*δ))) :
    Pool F R V (fun Z => ∀ W : World L, ∀ x, W.Sees Z x →
      (∀ m < j i, W.HasTapMod c t 0 (fun l w => f m (x l w))) →
      W.Has (gate L c (z+(Fintype.card σ:ℝ)⁻¹*δ) S)
        (fun l w => π (f (j i) (x l w)))) := by
  refine (Pool.residue ψ ha hg hub h).imp fun Z _ hZ W x hx hp => ?_
  have h' := hZ W x hx
  simp only [hs] at h'
  exact h' fun m hm _ hd => ((hp _ (hj hm)).mono hd).send_exact (fun _ => π)

theorem reversed_lane {P : Type} [DecidableEq P] {m : P → ℕ} (w : Word m) (p : P) :
    StrictAnti (fun j : Fin (m p) => Function.update w p j.rev) := by
  intro i j hij
  have hrev : j.rev < i.rev := by simp [hij]
  refine lt_of_le_of_ne ?_ ?_
  · intro k
    by_cases h : k = p
    · subst k; simpa using hrev.le
    simp [Function.update_of_ne h]
  intro heq
  exact hrev.ne (by simpa using congrFun heq p)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.jet_to_input
#print axioms Erdos137.Calibration.residue_to_input
#print axioms Erdos137.Calibration.reversed_lane
