import UpTensorLocalRate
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


variable (M' : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))

theorem same_rate {i : P} (hm : M i = M' i) (j : Fin (m i)) :
    localRate M R N S i j = localRate M' R N S i j := by
  unfold localRate
  refine congrArg₂ (· - ·) ?_ ?_
  · simp only [gamma,fronts,hm]
  unfold localJet
  refine sum_congr rfl fun u hu => ?_
  by_cases h : R.pos u = i
  · have hh : M (R.pos u) = M' (R.pos u) := by rw [h]; exact hm
    simp only [hh]
  simp [h]

theorem gamma_single (σ : K →+* ℂ) (i : P) (j : Fin (m i)) :
    gamma M S σ i j =
      gamma (m:=fun _ : Unit => m i) (fun _ => M i) (fun τ _ => S τ i) σ () j := rfl

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.same_rate
#print axioms Erdos137.Calibration.gamma_single
