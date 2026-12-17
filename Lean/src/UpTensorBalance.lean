import UpTensorUniform
import UpTensorSum
import UpTensorRank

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

theorem coord_average (i : P) (f : Fin (m i) → ℝ) :
    (𝔼 j : Word m, f (j i)) = 𝔼 a, f a := by
  refine (Fintype.expect_equiv (Equiv.piSplitAt i (fun r => Fin (m r))) _
    (fun y => f y.1) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product]
  simp

def units (j : Word m) :=
  ∑ u ∈ R.U, ∑ a ∈ R.slots u, (R.q u a (j (R.pos u)):ℝ) * (R.D u a).len

theorem savings_mean (hM : ∀ i, IsUnit (M i))
    (hq : ∀ k ∈ R.U, ∀ a ∈ R.slots k, ∀ l, R.q k a l ≤ N) :
    (𝔼 j, savings M R N j) = 𝔼 j, units R j := by
  unfold savings units
  simp only [expect_sum_comm]
  refine sum_congr rfl fun k hk => sum_congr rfl fun a ha => ?_
  let f := pivotSum (M (R.pos k)) (selectors K (R.q k a)) N
  rw [← expect_mul,← expect_mul,coord_average (R.pos k) f,
    coord_average (R.pos k) (fun b => (R.q k a b:ℝ)),expect_eq_sum_div_card,
    expect_eq_sum_div_card]
  unfold f
  rw [pivot_total _ _ (hM _) _ (hq k hk a ha)]

theorem gamma_mean (hM : ∀ i, IsUnit (M i)) (hS : ∀ σ i a, 0 < S σ i a) (i : P) :
    (𝔼 j : Word m, ∑ σ, gamma M S σ i (j i)) =
    𝔼 j : Word m, ∑ σ, Real.log (S σ i (j i)) := by
  rw [coord_average i (fun a => ∑ σ, gamma M S σ i a),
    coord_average i (fun a => ∑ σ, Real.log (S σ i a)),
    expect_eq_sum_div_card,expect_eq_sum_div_card,gamma_all M S i (hM _) (fun σ => hS σ i)]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.savings_mean
#print axioms Erdos137.Calibration.gamma_mean

