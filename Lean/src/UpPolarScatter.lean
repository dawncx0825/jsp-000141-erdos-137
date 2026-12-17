import UpPolarJetGroup
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone NumberField Finset Matrix
open scoped Classical BigOperators
noncomputable section
variable {I γ ξ α β : Type} {n N : ℕ}
    [Fintype I] [Fintype γ] [Fintype ξ]
    (E : γ × Fin n ≃ I) (U L : Finset β)
    (S : β → Finset α) (D : β → α → Band)
    (Δ : γ → Fin n → β → α → ℕ → ℝ)
    (δ : γ → Fin n → ξ → ℝ) (Q : ξ → ℝ)

def distribute (i : I) (k : β) (a : α) (j : ℕ) :=
  if k ∈ L then Δ (E.symm i).1 (E.symm i).2 k a j else 0

def scatter (i : I) (u : ξ) := δ (E.symm i).1 (E.symm i).2 u

theorem distribute_eq (hL : L ⊆ U) (x : ℝ)
    (h : ∀ g, (∑ i, ∑ k ∈ L, Cold.gain (D k) (S k) N (Δ g i k)) = x) :
    (∑ i, ∑ k ∈ U, Cold.gain (D k) (S k) N (distribute E L Δ i k)) =
      Fintype.card γ * x := by
  rw [← E.sum_comp,Fintype.sum_prod_type]
  suffices hh : ∀ g, (∑ i, ∑ k ∈ U, Cold.gain (D k) (S k) N
      (distribute E L Δ (E (g,i)) k)) = x by
    simp only [hh,sum_const,card_univ,nsmul_eq_mul]
  intro g
  refine Eq.trans ?_ (h g)
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_subset hL (f:=fun k => Cold.gain (D k) (S k) N
    (distribute E L Δ (E (g,i)) k)) (fun k _ hk => by simp [Cold.gain,distribute,hk])]
  refine sum_congr rfl fun k hk => ?_
  simp [Cold.gain,distribute,hk]

theorem scatter_eq (x : ℝ) (h : ∀ g, (∑ i, ∑ u, δ g i u * Q u) = x) :
    (∑ i, ∑ u, scatter E δ i u * Q u) = Fintype.card γ * x := by
  rw [← E.sum_comp,Fintype.sum_prod_type]
  simp only [scatter,Equiv.symm_apply_apply,h,sum_const,card_univ,nsmul_eq_mul]

theorem sweep_tally (hL : L ⊆ U) (x y : ℝ)
    (h : ∀ g, (∑ i, ∑ k ∈ L, Cold.gain (D k) (S k) N (Δ g i k)) = x)
    (h' : ∀ g, (∑ i, ∑ u, δ g i u * Q u) = y)
    (d t price : I → ℝ) (u : ℝ) (ht : ∀ i, t i = d i + u) :
    (∑ i, ((t i-d i)*price i -
      (∑ k ∈ U, Cold.gain (D k) (S k) N (distribute E L Δ i k)) -
      ∑ j, scatter E δ i j * Q j)) =
    u * (∑ i, price i) - Fintype.card γ * (x+y) := by
  simp only [ht,add_sub_cancel_left,sum_sub_distrib,← mul_sum,
    distribute_eq E U L S D Δ hL x h,scatter_eq E δ Q y h']
  ring

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.sweep_tally

