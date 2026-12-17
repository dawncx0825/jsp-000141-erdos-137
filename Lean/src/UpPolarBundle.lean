import UpPolarParent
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
variable {n : ℕ} {σ γ : Type} [Fintype γ]
  {F R : σ → Read L (fun _ => A₀.prod A)} {V : Read L (fun _ => A)}
  (M R₀ : σ → Matrix (Fin n) (Fin n) (𝓞 K)) (o : γ → ℝ) (r : ℕ → ℝ) (c : γ → Cut)
  (Φ : σ → γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
  (Ψ : γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  [Fact (¬ CountableInterFilter u.toFilter)]

structure RowSet (F R : σ → Read L (fun _ => A₀.prod A)) (V : Read L (fun _ => A))
    (base : σ → Read L (fun _ => A₀.prod A)) (H : ℝ) : Prop where
  depths : ∀ i, DepthRange (o i) H r
  units : ∀ l, (M l).det ≠ 0
  lower : ∀ l, (R₀ l).IsLowerTriangular
  invert : ∀ l, (R₀ l).det ≠ 0
  active : ∀ l i a, A₀.Typed (c i).J (Φ l i a)
  spare : ∀ i a, A.Typed (c i).J (Ψ i a)
  front : ∀ l, base l ⊔ univ.sup (fun i => frontRows (M l)
    (firstOf (Φ l i) Y) (lastOf (Ψ i) X) L (A₀.prod A) (c i) (o i) r) ≤ F l
  rear : ∀ l, base l ⊔ univ.sup (fun i => rearRows (R₀ l*M l)
    (firstOf (Φ l i) Y) (lastOf (Ψ i) X) L (A₀.prod A) (c i) (o i) r) ≤ R l
  common : ∀ i, levels L A (c i) (fun j => Ψ i (basis j)) (fun _ => mid (o i) r) ≤ V

variable {M R₀ o r c Φ Ψ} {base : σ → Read L (fun _ => A₀.prod A)}
    (h : RowSet M R₀ o r c Φ Ψ F R V base H)

include h in
theorem RowSet.tested [Fintype σ] [Nonempty σ] (l : σ) (i : γ) :
    Tested (Φ l i) (Ψ i) (M l) (R₀ l) (F l) (R l) V (c i) (o i) r :=
  tested_of_rows (h.active l i) (h.spare i) (h.lower l)
    ((le_sup (mem_univ i)).trans (le_sup_right.trans (h.front l)))
    ((le_sup (mem_univ i)).trans (le_sup_right.trans (h.rear l))) (h.common i)

include h in
theorem RowSet.blend (l : σ) :
    Read.Interp (1/2) (F l) (R l) (base l ⊔ univ.sup (fun i =>
      middleRows (firstOf (Φ l i) Y) (lastOf (Ψ i) X) L (A₀.prod A)
        (c i) (mid (o i) r))) := by
  refine Read.Interp.mono ((Read.interp_refl _ _).sup
    (Read.interp_finset_sup fun i _ => ?_)) (h.front l) (h.rear l) le_rfl
  exact rows_blend (h.active l i) (h.spare i) (h.depths i) (h.units l) (h.lower l) (h.invert l)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.RowSet.tested
#print axioms Erdos137.Calibration.RowSet.blend

