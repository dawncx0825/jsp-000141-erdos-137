import UpPolarTested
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

def bonus (σ : Type) [Fintype σ] (r : ℕ → ℝ) (k : ℕ) (i : Fin n) :=
  (Fintype.card σ:ℝ)⁻¹ * heightGain r k i

omit [Nonempty σ] in
theorem DepthRange.bonus_le (hd : DepthRange o H r) (hk : k ≤ i.val+1)
    (σ : Type) [Fintype σ] [Nonempty σ] :
    0 ≤ bonus σ r k i ∧ mid o r + bonus σ r k i ≤ H := by
  have hi : (Fintype.card σ:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fintype.card_pos (α:=σ)))
  have hu : 0 ≤ heightGain r k i := div_nonneg (sub_nonneg.mpr (hd.order hk)) (by norm_num)
  refine ⟨mul_nonneg (by positivity) hu,?_⟩
  refine (add_le_add le_rfl (mul_le_of_le_one_left hu hi)).trans ?_
  rw [depths_equal]
  linarith only [(hd.go k).2,(hd.rev i).2]

include h hj he in
theorem Tested.gate_input (hd : DepthRange o H r)
    {a : Fin n → S} (hm : residueMatch (R₀.map π) r i a k) :
    Pool F R V (fun Z => ∀ W : World L, ∀ x, W.Sees Z x →
      (∀ m < j i, W.HasTapMod c H 0 (fun l w => f m (x l w))) →
      W.Has (gate L c (mid o r+bonus σ r k i) S)
        (fun l w => π (f (j i) (x l w)))) := by
  refine residue_to_input f j hj (reduceForms π Ψ) π.toAddMonoidHom ?_ hm.1
    (reduce_typed _ π h.blank _) (hd.bonus_le hm.2.1 σ).2 (h.residual π hd hm)
  intro l
  rw [reduce_basis,he]
  rfl

include h hj he in
theorem Tested.jet_input (hd : DepthRange o H r) (hD : D ≤ B)
    (s : Jets.Slot p K) (hs : s.1 ≤ b.shifts) {q : Fin n → ℕ} {l : ℕ}
    (ha : Match (R₀*M) (selectors K q l) r p.val b.n i a k)
    (hm : ∀ W : World L, ∀ x, W.Sees (F u₀) x → ∀ j, l ≤ q j → 2*q j ≤ b.n ∧
      actual T W c s (C.rect D (o+r 0)) (q j) (fun t z => Φ (basis j) (x t z).1)) :
    Pool F R V (fun Z => ∀ W : World L, ∀ x, W.Sees Z x →
      (∀ m < j i, W.HasTapMod c H 0 (fun l w => f m (x l w))) →
      actual T W c s (C.rect D (mid o r+bonus σ r k i)) l
        (fun l w => f (j i) (x l w))) := by
  have hh := hd.bonus_le ha.2.1 σ
  exact jet_to_input T C Ψ f j hj he s l ha.1 (h.blank _)
    (add_nonneg hd.middle.1 hh.1) hh.2 (h.layer T C hd hD s hs ha hm)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.Tested.gate_input
#print axioms Erdos137.Calibration.Tested.jet_input


