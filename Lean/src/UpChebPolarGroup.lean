import UpChebPolarOrbitCost
import UpPolarAllGates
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

open OAI.NumberTheory.Transcendence.Arith Real
variable [IsGalois ℚ K]
  {Φ : σ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K)}
  {Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K)}
  {M R₀ : σ → Matrix (Fin n) (Fin n) (𝓞 K)}
  (h : ∀ l, Tested (Φ l) Ψ (M l) (R₀ l) (F l) (R l) V c o r)
  {I : Type} [PartialOrder I] (f : I → Y → 𝓞 K) (j : Fin n → I)
  (hj : StrictAnti j) (he : ∀ i, Ψ (basis i) = f (j i))
  (v : σ × Fin n → FinPlace K)

include h hj he in
theorem gate_group (hd : DepthRange o H r)
    (ht : mid o r + (Fintype.card σ:ℝ)⁻¹ * (r 0/2) ≤ t)
    (hv : Function.Injective (fun i => (v i).resPrime.val))
    (hf : ∀ i, (v i).f = 1)
    (hQ : ∀ l i, R₀ l i i = ((v (l,i)).resPrime.val : 𝓞 K)) :
    ∃ δ : Fin n → (σ × Fin n) × Gal(K/ℚ) → ℝ,
      (∀ i u, 0 ≤ δ i u ∧ mid o r + δ i u ≤ t) ∧
      (∑ i, ∑ u, δ i u * log (Nat.card (orbitField v u))) =
        ∑ l, ∑ i, bonus σ r 0 i * (Module.finrank ℚ K * log (v (l,i)).resPrime.val) ∧
      ∀ i u, Pool F R V (fun Z => ∀ W : World L, ∀ x, W.Sees Z x →
        (∀ m < j i, W.HasTapMod c t 0 (fun l w => f m (x l w))) →
        W.Has (gate L c (mid o r + δ i u) (orbitField v u))
          (fun l w => orbitMap v u (f (j i) (x l w)))) := by
  have hv' (l : σ) : Function.Injective (Prod.mk l : Fin n → σ × Fin n) :=
    fun _ _ eq => congrArg Prod.snd eq
  have provide (u : (σ × Fin n) × Gal(K/ℚ)) :=
    letI := Ideal.Quotient.field (orbitIdeal v u)
    (h u.1.1).gate_all (orbitMap v u) f j hj he hd ht u.1.2
      (orbit_zero v hv (Prod.mk u.1.1) (R₀ u.1.1) (hQ u.1.1) (hv' _) u.1.2 u.2)
  choose d hd' hsum hp using provide
  refine ⟨fun i u => d u i,fun i u => hd' u i,?_,fun i u => hp u i⟩
  rw [orbit_pay v hf _ (fun x => bonus σ r 0 x.2) (fun x g => hsum (x,g)),
    Fintype.sum_prod_type]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.gate_group
