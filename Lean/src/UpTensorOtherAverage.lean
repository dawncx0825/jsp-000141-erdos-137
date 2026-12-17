import UpTensorInserted
import UpTensorSame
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
include he ho in
theorem other_average (k : ℕ) (hM : ∀ i, IsUnit (M i)) (hr : ∀ σ, 0 < r σ)
    (hS : ∀ σ i a, 0 < S σ i a)
    (hq : ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ l, R.q k a l ≤ N) :
    (𝔼 j, otherRate M R N r S p E k j) = (𝔼 w, original R r S k w) -
      (𝔼 i, localRate M R N S p i) := by
  have ht := Fintype.expect_equiv E
    (fun x => otherRate M R N r S p E k x.1 + localRate M R N S p x.2)
    (expected M R N r S k) (fun x => (insert_rate M R N r S p E he ho k x.1 x.2).symm)
  rw [← univ_product_univ,expect_product,expected_mean M R N r S k hM hr hS hq] at ht
  simp only [expect_add_distrib,expect_const univ_nonempty] at ht
  exact eq_sub_of_add_eq ht

omit [∀ i, Nonempty (Fin (m i))] [Fintype γ] [Nonempty γ] in
theorem same_other (k : ℕ) (M' : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
    (heq : ∀ i, i ≠ p → M i = M' i) :
    otherRate M R N r S p E k = otherRate M' R N r S p E k := by
  funext j
  unfold otherRate
  exact congrArg (_ + ·) (sum_congr rfl fun i hi =>
    same_rate M R N S M' (heq i (mem_erase.mp hi).1) _)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.other_average
#print axioms Erdos137.Calibration.same_other
