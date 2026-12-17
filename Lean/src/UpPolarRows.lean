import UpPolarLower
import UpOrthoUniform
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
  {W : World L} (M R₀ : Matrix (Fin n) (Fin n) (𝓞 K)) {a : Fin n → 𝓞 K}
  {F R : Read L (fun _ => A₀.prod A)} {V : Read L (fun _ => A)}
  (Φ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
  (Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))


variable (φ : (Fin n → 𝓞 K) →ₗ[𝓞 K] W.Val (fun _ => 𝓞 K))

theorem product_rows (j : Fin n) :
    (R₀*M) j = combine M (R₀ j) := by
  rw [combine_eq M (R₀ j)]
  funext k
  rw [Finset.sum_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem tap_product (i : Fin n)
    (h : ∀ j, R₀ i j ≠ 0 → W.HasTapMod c t 0 (φ (M j))) :
    W.HasTapMod c t 0 (φ ((R₀*M) i)) := by
  rw [product_rows]
  change W.HasTapMod c t 0 ((φ.comp (combine M)) (R₀ i))
  refine tap_sum _ _ fun j hj => ?_
  rw [LinearMap.comp_apply,basis,combine_one M j]
  exact h _ hj

theorem tap_recover (hn : M.det ≠ 0)
    (h : ∀ j, W.HasTapMod c t 0 (φ (M j))) (j : Fin n) :
    W.HasTapMod c t 0 (φ (basis j)) := by
  have ht := tap_product M M.adjugate φ j fun l _ => h l
  rw [Matrix.adjugate_mul] at ht
  have he : (M.det • (1 : Matrix (Fin n) (Fin n) (𝓞 K))) j = M.det • basis j := by
    funext l
    by_cases hj : j = l
    · subst l; simp [basis]
    simp [basis,Matrix.one_apply,hj,Pi.single_eq_of_ne (Ne.symm hj)]
  rw [he,map_smul] at ht
  exact World.HasTapMod.of_mul (a:=M.det) ht hn

theorem tap_first (h : DepthRange o H r) (ht : R₀.IsLowerTriangular)
    (hp : ∀ j : Fin n, W.HasTapMod c (o+r (j.val+1)) 0 (φ (M j))) (i : Fin n) :
    W.HasTapMod c (o+r (i.val+1)) 0 (φ ((R₀*M) i)) := by
  refine tap_product M R₀ φ i fun j hj => (hp j).mono ?_
  have hji : j ≤ i := le_of_not_gt fun hij => hj (ht hij)
  exact add_le_add le_rfl (h.order (Nat.succ_le_succ hji))

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.tap_recover
#print axioms Erdos137.Calibration.tap_first

