import UpPolarInput
import UpPolarStep
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone NumberField Finset Matrix
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n N : ℕ}
    {α β σ : Type} [Fintype σ] [Nonempty σ]
    (r : ℕ → ℝ) (U : Finset β) (S : β → Finset α) (D : β → α → Band)
    (q : β → α → Fin n → ℕ) (M : σ → Matrix (Fin n) (Fin n) (𝓞 K))

def jetDiscount (N : ℕ) (l : σ) (i : Fin n) :=
  ∑ k ∈ U, ∑ a ∈ S k, pivotSum (M l) (selectors K (q k a)) N i * (D k a).len

theorem collect_rows (d : Fin n → β → α → ℕ → ℝ)
    (e : β → α → Fin n → ℝ) (he : ∀ k ∈ U, ∀ a ∈ S k,
      (∑ i, ∑ j ∈ range N, d i k a j) = ∑ i, e k a i) :
    (∑ i, ∑ k ∈ U, Cold.gain (D k) (S k) N (d i k)) =
    ∑ i, ∑ k ∈ U, ∑ a ∈ S k, e k a i * (D k a).len := by
  rw [sum_comm, sum_comm (s:=univ) (t:=U)]
  refine sum_congr rfl fun k hk => ?_
  unfold Cold.gain
  rw [sum_comm, sum_comm (s:=univ) (t:=S k)]
  refine sum_congr rfl fun a ha => ?_
  simp only [← mul_sum,← sum_mul,he k hk a ha,mul_comm (D k a).len]

theorem jet_tally (l : σ) (d : Fin n → β → α → ℕ → ℝ)
    (he : ∀ k ∈ U, ∀ a ∈ S k, (∑ i, ∑ j ∈ range N, d i k a j) =
      ∑ i, bonus σ r 0 i * pivotSum (M l) (selectors K (q k a)) N i) :
    (∑ i, ∑ k ∈ U, Cold.gain (D k) (S k) N (d i k)) =
    ∑ i, bonus σ r 0 i * jetDiscount U S D q M N l i := by
  rw [collect_rows U S D d (fun k a i => bonus σ r 0 i *
    pivotSum (M l) (selectors K (q k a)) N i) he]
  simp only [jetDiscount,mul_sum,mul_assoc]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.jet_tally
