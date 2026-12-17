import UpPolarLane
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

def reduceForms (Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K)) :
    (Fin n → S) →ₗ[S] (Y → S) :=
  ∑ j, (LinearMap.proj j).smulRight (π ∘ Ψ (basis j))

theorem reduce_apply (w : Fin n → 𝓞 K) :
    reduceForms π Ψ (π ∘ w) = π ∘ Ψ w := by
  funext y
  simp only [reduceForms,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Finset.sum_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul]
  conv_rhs => rw [decompose w,map_sum,Finset.sum_apply,map_sum]
  simp

theorem reduce_basis (i : Fin n) :
    reduceForms π Ψ (Pi.single i 1) = π ∘ Ψ (basis i) := by
  rw [← reduce_apply Ψ π]
  congr 1
  funext j
  by_cases h : j = i
  · subst j;simp [basis]
  simp [basis,Pi.single_eq_of_ne h]

theorem reduce_product (i : Fin n) :
    reduceForms π (Ψ.comp (combine M)) ((R₀.map π) i) = π ∘ Ψ ((R₀*M) i) := by
  rw [product_rows]
  exact reduce_apply _ π (R₀ i)

theorem reduce_typed (hg : ∀ z, A.Typed c.J (Ψ z)) (w : Fin n → S) :
    A.Typed c.J (reduceForms π Ψ w) := by
  intro x y h
  simp only [reduceForms,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Finset.sum_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul]
  exact sum_congr rfl fun j _ => by rw [hg _ h]

theorem reduced_triangle (hl : R₀.IsLowerTriangular) :
    (R₀.map π).IsLowerTriangular := by
  intro i j hij
  simp [hl hij]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.reduce_product
#print axioms Erdos137.Calibration.reduce_basis
#print axioms Erdos137.Calibration.reduce_typed
