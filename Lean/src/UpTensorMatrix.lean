import UpTensorPredict
import ScalarFrameGSMoment

namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {m : P → ℕ} {n : ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  (e : Fin n ≃ (∀ i, Fin (m i)))
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter ProbeCalculus.BProbe
open scoped BigOperators
open Matrix Cold Erdos137.Price
variable {Y Z : Type} [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
  (Φ : ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))

def tensor : Matrix (Fin n) (∀ r, Fin (m r)) (𝓞 K) := Matrix.of (productRow M e)

def datum (j : ∀ r, Fin (m r)) := Φ (Pi.single j 1)

omit [NumberField K] in
theorem expansion (i : Fin n) (x : Y) :
    output M e Φ i x = (tensor M e *ᵥ fun j => datum Φ j x) i := by
  let r := tensor M e i
  have he : r = ∑ j, r j • (Pi.single j (1:𝓞 K) : (∀ r, Fin (m r)) → 𝓞 K) := by
    ext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl.symm]
    simp
  change Φ r x = _
  rw [he,map_sum,Finset.sum_apply]
  exact sum_congr rfl fun j _ => by rw [map_smul]; rfl

variable (U : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ)
def lower : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun j k => ∏ i, U i (e j i) (e k i))

omit [DecidableEq P] in
theorem lower_tri (he : Monotone e.symm) (hu : ∀ i, (U i).IsLowerTriangular) :
    (lower e U).IsLowerTriangular := by
  intro j k hj
  have h : ¬ e k ≤ e j := by
    intro hle
    exact hj.not_ge (by simpa using he hle)
  have h' : ∃ i, e j i < e k i := by
    by_contra! hn
    exact h hn
  obtain ⟨i,hi⟩ := h'
  exact prod_eq_zero (mem_univ i) (hu i hi)

omit [DecidableEq P] in
theorem lower_diag (hu : ∀ i a, U i a a = 1) (j : Fin n) : lower e U j j = 1 := by
  simp [lower,hu]

omit [NumberField K] [DecidableEq P] in
theorem product_mul (σ : K →+* ℂ) (j : Fin n) (a : ∀ r, Fin (m r)) :
    (lower e U * overC (tensor M e) σ) j a =
      ∏ i, (U i * overC (M i) σ) (e j i) (a i) := by
  simp only [Matrix.mul_apply,Fintype.prod_sum]
  refine Fintype.sum_equiv e _ _ fun k => ?_
  let f := σ.comp (algebraMap (𝓞 K) K)
  change (∏ i, U i (e j i) (e k i)) * f (∏ i, M i (e k i) (a i)) = _
  rw [map_prod,← prod_mul_distrib]
  rfl

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.product_mul
#print axioms Erdos137.Calibration.lower_tri
