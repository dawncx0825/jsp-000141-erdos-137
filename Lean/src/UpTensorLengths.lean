import UpTensorVariance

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

variable (r : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)

def gamma (σ : K →+* ℂ) (i : P) (a : Fin (m i)) :=
  fronts M S σ i (a.val+1) - fronts M S σ i a.val

def lengthAt (σ : K →+* ℂ) (i : P) (a : Fin (m i)) :=
  Real.exp (gamma M S σ i a)

omit [Fintype P] [DecidableEq P] in
theorem length_eq {σ : K →+* ℂ} {i : P} (ν : Fin (m i) → ℝ)
    (hp : ∀ a, 0 < ν a)
    (hv : ∀ l, fronts M S σ i l = ∑ x : Reverse.Before (m i) l, Real.log (ν x.val)) :
    lengthAt M S σ i = ν := by
  have hh (l : ℕ) : fronts M S σ i l =
      ∑ a : Fin (m i), if a.val < l then Real.log (ν a) else 0 := by
    rw [hv,← sum_filter]
    exact (sum_subtype (p:=fun a : Fin (m i) => a.val < l)
      (univ.filter fun a => a.val < l) (by simp) (fun a => Real.log (ν a))).symm
  funext a
  rw [lengthAt,gamma,hh,hh,← sum_sub_distrib,sum_eq_single_of_mem a (mem_univ _)]
  · simp [Real.exp_log (hp a)]
  intro b _ hb
  have : (b.val < a.val+1) = (b.val < a.val) := by simp only [eq_iff_iff]; omega
  simp only [this,sub_self]

omit [DecidableEq P] in
theorem size_log (hr : ∀ σ, 0 < r σ) (σ : K →+* ℂ) (j : ∀ i, Fin (m i)) :
    Real.log (size r (lengthAt M S) σ j) = Real.log (r σ) + ∑ i, gamma M S σ i (j i) := by
  simp only [size,lengthAt,← Real.exp_sum,Real.log_mul (hr σ).ne' (Real.exp_pos _).ne',
    Real.log_exp]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.length_eq
#print axioms Erdos137.Calibration.size_log
