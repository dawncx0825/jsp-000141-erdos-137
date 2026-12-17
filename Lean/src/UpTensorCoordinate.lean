import UpTensorOtherAverage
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
variable {α β : Type}

variable (R : Ledger K P α β m) (N : ℕ)
  (r : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)


variable {γ : Type} [Fintype γ] [Nonempty γ] (p : P) [NeZero (m p)]
    (E : γ × Fin (m p) ≃ Word m)
    (he : ∀ j i, E (j,i) p = i)
    (ho : ∀ j i u, u ≠ p → E (j,i) u = E (j,0) u)


variable [∀ i, Nonempty (Fin (m i))]

def offsetPrice (k : ℕ) := (𝔼 w, original R r S k w) - (𝔼 i, localRate M R N S p i)

include he ho in
theorem one_coordinate (k : ℕ) (M' : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
    (hM : ∀ i, IsUnit (M i)) (hM' : ∀ i, IsUnit (M' i))
    (hr : ∀ σ, 0 < r σ) (hS : ∀ σ i a, 0 < S σ i a)
    (hq : ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ l, R.q k a l ≤ N)
    (heq : ∀ i, i ≠ p → M i = M' i)
    (D : ℝ) (step : ∀ i, Fin (m i) → ℝ)
    (zero : ∀ j, step p j = 0) (h : Fin (m p) → ℝ) :
    let d (w : Word m) := D + ∑ i, step i (w i)
    (m p:ℝ)*(price (expected M R N r S k) (fun w => d w + h (w p)) -
      price (expected M' R N r S k) d) =
      mainBill h (fun i => offsetPrice M R N r S p k + ∑ σ, gamma M S σ p i)
        (localJet M R N p) := by
  let z (j : γ) := D + ∑ i ∈ univ.erase p, step i (E (j,0) i)
  have hd (j) (i) : D + ∑ u, step u (E (j,i) u) = z j := by
    rw [← sum_erase_add _ _ (mem_univ p),zero,add_zero]
    exact congrArg (D + ·) (sum_congr rfl fun u hu => by rw [ho j i u (mem_erase.mp hu).1])
  dsimp only [offsetPrice]
  rw [← other_average M R N r S p E he ho k hM hr hS hq]
  refine inserted_change M R N r S p E he ho k M' hM hM' hS hq
    (same_other M R N r S p E k M' heq) _ _ z h hd ?_
  intro j i
  rw [he,hd]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.one_coordinate
