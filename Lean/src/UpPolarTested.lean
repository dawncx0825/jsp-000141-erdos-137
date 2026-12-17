import UpPolarReduce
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

structure Tested (Φ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
    (Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
    (M R₀ : Matrix (Fin n) (Fin n) (𝓞 K))
    (F R : Read L (fun _ => A₀.prod A)) (V : Read L (fun _ => A)) (c : Cut)
    (o : ℝ) (r : ℕ → ℝ) : Prop where
  original : ∀ v, A₀.Typed c.J (Φ v)
  blank : ∀ v, A.Typed c.J (Ψ v)
  lower : R₀.IsLowerTriangular
  primal : ∀ j : Fin n, ExactAt F c (o+r (j.val+1)) (fun z => Φ (M j) z.1)
  high : ∀ j, ExactAt F c (o+r 0) (fun z => Ψ (basis j) z.2)
  reverse : ∀ j, ExactAt R c (back o r j) (coupled (Φ ((R₀*M) j)) (Ψ (basis j)))
  common : ∀ j, ExactAt V c (mid o r) (Ψ (basis j))

variable {Φ Ψ M R₀}
variable (h : Tested Φ Ψ M R₀ (F u₀) (R u₀) V c o r)

include h in
theorem Tested.first (hd : DepthRange o H r) (j : Fin n) :
    ExactAt (F u₀) c (o+r (j.val+1)) (fun z => Φ ((R₀*M) j) z.1) :=
  fun W x hx => tap_first M R₀ (viewMap Φ (W:=W) (fun t w => (x t w).1)) hd h.lower
    (fun l => h.primal l W x hx) j

include h in
theorem Tested.residual (hd : DepthRange o H r)
    {a : Fin n → S} (hm : residueMatch (R₀.map π) r i a k) :
    Attached (F u₀) (R u₀) V (fun x => gateRead c L A (reduceForms π Ψ a)
      (mid o r+x*heightGain r k i)) := by
  refine residue_attached (reduceForms π (Φ.comp (combine M))) (reduceForms π Ψ)
    hm hd (reduce_typed _ π (fun z => h.original (combine M z))) (reduce_typed _ π h.blank)
    ?_ ?_ ?_ ?_
  · intro j
    rw [reduce_product]
    exact (h.first hd j).project π.toAddMonoidHom
  · intro j
    rw [reduce_basis]
    exact (h.high j).project π.toAddMonoidHom
  · intro j
    rw [reduce_product,reduce_basis]
    have he : coupled (π ∘ Φ ((R₀*M) j)) (π ∘ Ψ (basis j)) =
        π.toAddMonoidHom ∘ coupled (Φ ((R₀*M) j)) (Ψ (basis j)) := by
      funext z; simp [coupled]
    rw [he]
    exact (h.reverse j).project π.toAddMonoidHom
  intro j
  rw [reduce_basis]
  exact (h.common j).project π.toAddMonoidHom

include h in
theorem Tested.layer (hd : DepthRange o H r) (hD : D ≤ B)
    (s : Jets.Slot p K) (hs : s.1 ≤ b.shifts) {q : Fin n → ℕ} {l : ℕ}
    (ha : Match (R₀*M) (selectors K q l) r p.val b.n i a k)
    (hm : ∀ W : World L, ∀ x, W.Sees (F u₀) x → ∀ j, l ≤ q j → 2*q j ≤ b.n ∧
      actual T W c s (C.rect D (o+r 0)) (q j) (fun t z => Φ (basis j) (x t z).1)) :
    Attached (F u₀) (R u₀) V (fun x => ray T C c D s l A (Ψ a)
      (mid o r+x*heightGain r k i)) :=
  match_attached T C Φ Ψ s hs ha hd hD h.original h.blank (h.first hd)
    h.high hm h.reverse h.common

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.Tested.residual
#print axioms Erdos137.Calibration.Tested.layer
