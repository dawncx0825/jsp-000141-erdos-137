import UpTensorBalance
import UpTensorChoose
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
  [∀ i, Nonempty (Fin (m i))]

def overhead (K : Type) [Field K] [NumberField K] :=
  ∑ _ : K →+* ℂ, (Real.log 2 + 7)

def expected (k : ℕ) (j : Word m) :=
  (∑ σ, (Real.log (r σ) + (∑ u, gamma M S σ u (j u)) - Real.log k)) - savings M R N j

def original (k : ℕ) (j : Word m) :=
  (∑ σ, (Real.log (size r S σ j) - Real.log k)) - units R j

omit [∀ i, Nonempty (Fin (m i))] in
theorem nominal_eq (k : ℕ) (j : Word m) :
    nominal M R N r S k j = expected M R N r S k j + overhead K := by
  unfold nominal expected overhead
  rw [sub_add_eq_add_sub,← sum_add_distrib]
  simp only [add_assoc]

theorem expected_mean (k : ℕ) (hM : ∀ i, IsUnit (M i)) (hr : ∀ σ, 0 < r σ)
    (hS : ∀ σ i a, 0 < S σ i a)
    (hq : ∀ u ∈ R.U, ∀ a ∈ R.slots u, ∀ l, R.q u a l ≤ N) :
    (𝔼 j, expected M R N r S k j) = 𝔼 j, original R r S k j := by
  have hs (σ : K →+* ℂ) (j : Word m) : Real.log (size r S σ j) =
      Real.log (r σ) + ∑ u, Real.log (S σ u (j u)) := by
    rw [size,Real.log_mul (hr σ).ne' (prod_pos fun u _ => hS σ u _).ne',
      Real.log_prod fun u _ => (hS σ u _).ne']
  unfold expected original
  simp only [hs,sum_sub_distrib,sum_add_distrib,expect_sub_distrib,expect_add_distrib,
    savings_mean M R N hM hq]
  suffices hw : (𝔼 j : Word m, ∑ σ, ∑ u, gamma M S σ u (j u)) =
      𝔼 j : Word m, ∑ σ, ∑ u, Real.log (S σ u (j u)) by rw [hw]
  rw [show (fun j : Word m => ∑ σ, ∑ u, gamma M S σ u (j u)) =
    (fun j => ∑ u, ∑ σ, gamma M S σ u (j u)) from funext fun j => sum_comm,
    show (fun j : Word m => ∑ σ, ∑ u, Real.log (S σ u (j u))) =
    (fun j => ∑ u, ∑ σ, Real.log (S σ u (j u))) from funext fun j => sum_comm]
  simp only [expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hh := gamma_mean M S hM hS i
  simpa only [expect_sum_comm] using hh

theorem common_price (k : ℕ) (hM : ∀ i, IsUnit (M i)) (hr : ∀ σ, 0 < r σ)
    (hS : ∀ σ i a, 0 < S σ i a)
    (hq : ∀ u ∈ R.U, ∀ a ∈ R.slots u, ∀ l, R.q u a l ≤ N) (t : ℝ) :
    price (expected M R N r S k) (fun _ => t) = t * 𝔼 j, original R r S k j := by
  rw [price,← mul_expect,expected_mean M R N r S k hM hr hS hq]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.nominal_eq
#print axioms Erdos137.Calibration.common_price
