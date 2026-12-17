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




def firstOf (Y : Type) : (Fin n → 𝓞 K) →ₗ[𝓞 K] (X × Y → 𝓞 K) where
  toFun v z := Φ v z.1
  map_add' a b := by ext x; simp
  map_smul' a b := by ext x; simp

def lastOf (X : Type) : (Fin n → 𝓞 K) →ₗ[𝓞 K] (X × Y → 𝓞 K) where
  toFun v z := Ψ v z.2
  map_add' a b := by ext x; simp
  map_smul' a b := by ext x; simp

variable {Φ Ψ M R₀}
variable (hp : ∀ a, A₀.Typed c.J (Φ a)) (hq : ∀ a, A.Typed c.J (Ψ a))
include hp in
theorem first_typed (A : Env Y) (a) :
    (A₀.prod A).Typed c.I (firstOf Φ Y a) :=
  fun _ _ h => (hp a).mono c.le h.1

include hq in
theorem last_typed (A₀ : Env X) (a) :
    (A₀.prod A).Typed c.I (lastOf Ψ X a) :=
  fun _ _ h => (hq a).mono c.le h.2

variable [Fact (¬ CountableInterFilter u.toFilter)]
local notation "ff" => firstOf Φ Y
local notation "gg" => lastOf Ψ X

include hp hq in
theorem tested_of_rows (hl : R₀.IsLowerTriangular)
    (hf : frontRows M ff gg L (A₀.prod A) c o r ≤ F u₀)
    (hr : rearRows (R₀*M) ff gg L (A₀.prod A) c o r ≤ R u₀)
    (hv : levels L A c (fun j => Ψ (basis j)) (fun _ => mid o r) ≤ V) :
    Tested Φ Ψ M R₀ (F u₀) (R u₀) V c o r := by
  refine ⟨hp,hq,hl,?_,?_,?_,?_⟩
  · exact (level_le (fun l => first_typed hp A (M l))).mp (le_sup_left.trans hf)
  · exact (level_le (fun l => last_typed hq A₀ (basis l))).mp (le_sup_right.trans hf)
  · exact (level_le (pair_typed (R₀*M) ff gg (first_typed hp A)
      (last_typed hq A₀))).mp (le_sup_left.trans hr)
  exact (level_le (fun l => (hq (basis l)).mono c.le)).mp hv

include hp hq in
theorem rows_blend (hd : DepthRange o H r) (hm : M.det ≠ 0)
    (hl : R₀.IsLowerTriangular) (hr : R₀.det ≠ 0) :
    Read.Interp (1/2) (frontRows M ff gg L (A₀.prod A) c o r)
      (rearRows (R₀*M) ff gg L (A₀.prod A) c o r)
      (middleRows ff gg L (A₀.prod A) c (mid o r)) :=
  rows_interp M R₀ ff gg hd hm hl hr (first_typed hp A) (last_typed hq A₀)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.tested_of_rows
#print axioms Erdos137.Calibration.rows_blend
