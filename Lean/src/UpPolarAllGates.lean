import UpPolarInput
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



variable {S : Type} [Field S] [Finite S] (π : 𝓞 K →+* S)
  (M R₀ : Matrix (Fin n) (Fin n) (𝓞 K))


variable {Φ Ψ M R₀}
variable (h : Tested Φ Ψ M R₀ (F u₀) (R u₀) V c o r)
    {I : Type} [PartialOrder I] (f : I → Y → 𝓞 K) (j : Fin n → I)
    (hj : StrictAnti j) (he : ∀ i, Ψ (basis i) = f (j i))

include h hj he in
theorem Tested.gate_all (hd : DepthRange o H r)
    (ht : mid o r + (Fintype.card σ:ℝ)⁻¹ * (r 0/2) ≤ t)
    (e : Fin n) (hπ : ∀ i, (R₀.map π) i i = 0 ↔ i = e) :
    ∃ δ : Fin n → ℝ,
      (∀ i, 0 ≤ δ i ∧ mid o r + δ i ≤ t) ∧
      (∑ i, δ i) = bonus σ r 0 e ∧
      ∀ i, Pool F R V (fun Z => ∀ W : World L, ∀ x, W.Sees Z x →
        (∀ m < j i, W.HasTapMod c t 0 (fun l w => f m (x l w))) →
        W.Has (gate L c (mid o r+δ i) S)
          (fun l w => π (f (j i) (x l w)))) := by
  obtain ⟨a,k,hm,hs⟩ := residue_match _ e (reduced_triangle π R₀ h.lower)
    hπ r hd.order hd.nonneg
  have hb (i) : mid o r + bonus σ r (k i) i ≤ t :=
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm i).2.2.2.2 (by positivity))) ht
  refine ⟨fun i => bonus σ r (k i) i,fun i => ⟨(hd.bonus_le (hm i).2.1 σ).1,hb i⟩,?_,?_⟩
  · unfold bonus heightGain
    rw [← mul_sum,hs]
  intro i
  refine residue_to_input f j hj (reduceForms π Ψ) π.toAddMonoidHom ?_ (hm i).1
    (reduce_typed _ π h.blank _) (hb i) (h.residual π hd (hm i))
  intro l
  rw [reduce_basis,he]
  rfl

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.Tested.gate_all

