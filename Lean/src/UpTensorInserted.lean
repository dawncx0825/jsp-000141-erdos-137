import UpTensorLocalRate
import UpTensorPriceChange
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

def otherRate (k : ℕ) (j : γ) :=
  (∑ σ, (Real.log (r σ) - Real.log k)) +
    ∑ i ∈ univ.erase p, localRate M R N S i (E (j,0) i)

include he ho in
theorem insert_rate (k : ℕ) (j : γ) (i : Fin (m p)) :
    expected M R N r S k (E (j,i)) = otherRate M R N r S p E k j + localRate M R N S p i := by
  rw [separate_rates,← sum_erase_add _ _ (mem_univ p),he]
  unfold otherRate
  rw [add_assoc]
  refine congrArg (_ + ·) (congrArg (· + _) (sum_congr rfl fun u hu => ?_))
  rw [ho j i u (mem_erase.mp hu).1]

include he ho in
theorem inserted_change (k : ℕ) (M' : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
    (hM : ∀ i, IsUnit (M i)) (hM' : ∀ i, IsUnit (M' i)) (hS : ∀ σ i a, 0 < S σ i a)
    (hq : ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ l, R.q k a l ≤ N)
    (hother : otherRate M R N r S p E k = otherRate M' R N r S p E k)
    (d d₀ : Word m → ℝ) (z : γ → ℝ) (h : Fin (m p) → ℝ)
    (hd : ∀ j i, d₀ (E (j,i)) = z j) (hd' : ∀ j i, d (E (j,i)) = z j + h i) :
    (m p:ℝ)*(price (expected M R N r S k) d - price (expected M' R N r S k) d₀) =
      mainBill h (fun i => (𝔼 j, otherRate M R N r S p E k j) + ∑ σ, gamma M S σ p i)
        (localJet M R N p) := by
  refine price_difference E _ _ d d₀ h _ _
    (fun j => otherRate M R N r S p E k j - (𝔼 j, otherRate M R N r S p E k j)) z hd hd' ?_ ?_ ?_
  · intro j i
    rw [insert_rate M R N r S p E he ho,localRate]
    ring
  · rw [expect_sub_distrib,expect_const univ_nonempty,sub_self]
  intro j
  simp only [insert_rate M R N r S p E he ho,insert_rate M' R N r S p E he ho,
    sum_add_distrib,hother,localRate_total M R N S M' hM hM' hS hq]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.inserted_change
