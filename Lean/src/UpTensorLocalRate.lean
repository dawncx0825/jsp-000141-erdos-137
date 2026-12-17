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
  (r : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)

def localJet (i : P) (j : Fin (m i)) : ℝ :=
  ∑ u ∈ R.U, if h : R.pos u = i then
    ∑ a ∈ R.slots u, pivotSum (M (R.pos u)) (selectors K (R.q u a)) N
      (Fin.cast (congrArg m h.symm) j) * (R.D u a).len else 0

def localRate (i : P) (j : Fin (m i)) :=
  (∑ σ, gamma M S σ i j) - localJet M R N i j

theorem localJet_sum (j : Word m) : ∑ i, localJet M R N i (j i) = savings M R N j := by
  unfold localJet savings
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_eq_single (R.pos u)]
  · simp
  · intro i hi h; simp [Ne.symm h]
  simp

theorem separate_rates (k : ℕ) (j : Word m) :
    expected M R N r S k j = (∑ σ, (Real.log (r σ) - Real.log k)) +
      ∑ i, localRate M R N S i (j i) := by
  simp only [expected,localRate,sum_sub_distrib,sum_add_distrib,localJet_sum]
  rw [sum_comm (f:=fun i σ => gamma M S σ i (j i))]
  ring

theorem localJet_total (hM : ∀ i, IsUnit (M i))
    (hq : ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ l, R.q k a l ≤ N) (i : P) :
    (∑ j, localJet M R N i j) =
      ∑ u ∈ R.U, if R.pos u = i then
        ∑ a ∈ R.slots u, (∑ j, (R.q u a j:ℝ)) * (R.D u a).len else 0 := by
  unfold localJet
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  by_cases h : R.pos u = i
  · subst i
    simp only [dite_true,ite_true,Fin.cast_refl,id_eq]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [← sum_mul,pivot_total _ _ (hM _) N (hq u hu a ha)]
  simp [h]

theorem localRate_total (M' : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
    (hM : ∀ i, IsUnit (M i)) (hM' : ∀ i, IsUnit (M' i)) (hS : ∀ σ i a, 0 < S σ i a)
    (hq : ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ l, R.q k a l ≤ N) (i : P) :
    (∑ j, localRate M R N S i j) = ∑ j, localRate M' R N S i j := by
  unfold localRate
  rw [sum_sub_distrib,sum_sub_distrib,localJet_total M R N hM hq,
    localJet_total M' R N hM' hq,gamma_all M S i (hM _) (fun σ => hS σ i),
    gamma_all M' S i (hM' _) (fun σ => hS σ i)]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.separate_rates
#print axioms Erdos137.Calibration.localRate_total
