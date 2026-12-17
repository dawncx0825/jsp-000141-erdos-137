import UpChebPolarActual
import UpPolarTotals
import UpTensorNominal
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
  {v : FinPlace K} {B : ℝ}
  {Y : Type} [Fintype Y] [Nonempty Y] {A : Env Y}
  {κ : ℝ} (L : ScaledModel v κ) (c : Cut)
  (Φ : ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
open Cold
variable {X σ : Type} [Finite X] [Nonempty X] {A₀ : Env X} [Fintype σ] [Nonempty σ]
  {P₁ P₂ : σ → Read L.series (fun _ => A₀.prod A)}

open Erdos137.Scalar.Frame.Clear
variable (V : Read L.series (fun _ => A))
    {γ : Type} [Fintype γ] (A' : γ × Fin n ≃ Word m)
    (d H : Word m → ℝ)
    (U : Finset β) (l : β → σ) (q : β → α → Fin n → ℕ)
    (M₁ Q₁ : σ → Matrix (Fin n) (Fin n) (𝓞 K))
    (o : γ → ℝ) (r : ℕ → ℝ)
    (X₀ : σ → γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
    (Y₀ : γ → (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
    (ρ : σ × Fin n → FinPlace K) {top : ℝ}


def jetRate (s : σ) (i : Fin n) : ℝ :=
  ∑ k ∈ U, if l k = s then ∑ a ∈ R.slots k,
    (pivotSum (M₁ s) (selectors K (q k a)) N i : ℝ) * (R.D k a).len else 0

def residueRate (s : σ) (i : Fin n) : ℝ :=
  Module.finrank ℚ K * Real.log (ρ (s,i)).resPrime.val

omit [Fintype P] [DecidableEq P] [Nonempty σ] in
theorem jetPay_sum :
    jetPay R N U l q M₁ r = ∑ s, ∑ i, bonus σ r 0 i * jetRate R N U l q M₁ s i := by
  unfold jetPay jetRate
  rw [sum_comm (f:=fun s i => bonus σ r 0 i * _)]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s:=univ) (t:=U)]
  simp [mul_assoc]

omit [Fintype P] [DecidableEq P] in
theorem totalPay_sum :
    jetPay R N U l q M₁ r + residuePay r ρ =
      (𝔼 s, extraBill (r 0) (fun i : Fin n => r (i.val+1))
        (jetRate R N U l q M₁ s) (residueRate ρ s))/2 := by
  rw [jetPay_sum]
  exact averaged_extra r _ _

variable (r₁ : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)
    [∀ i, Nonempty (Fin (m i))]

theorem sum_nominal (k : ℕ) (hM : ∀ i, IsUnit (M i)) (hr : ∀ σ, 0 < r₁ σ)
    (hS : ∀ σ i a, 0 < S σ i a)
    (hq : ∀ u ∈ R.U, ∀ a ∈ R.slots u, ∀ i, R.q u a i ≤ N) :
    (∑ j, nominal M R N r₁ S k j) = (∑ j, original R r₁ S k j) +
      Fintype.card (Word m) * overhead K := by
  simp only [nominal_eq,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  have hx := expected_mean M R N r₁ S k hM hr hS hq
  simp only [expect_eq_sum_div_card,card_univ] at hx
  rw [(div_left_inj' (by positivity : (Fintype.card (Word m):ℝ) ≠ 0)).mp hx]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.totalPay_sum
#print axioms Erdos137.Calibration.sum_nominal
