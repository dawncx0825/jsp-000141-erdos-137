import ScalarContact

namespace Erdos137.Price
open Real Finset Erdos137.Scalar
open scoped Classical
noncomputable section

theorem lower_triangle (L : ℕ) (C : ℕ → ℕ → ℝ) (hs : ∀ i j, C i j = C j i) :
    (∑ i ∈ range L, ∑ j ∈ range L, C i j)/2 =
      ∑ i ∈ range L, (C i i/2 + ∑ j ∈ range i, C i j) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have he (i : ℕ) :
        (∑ j ∈ range (L+1), C i j) = (∑ j ∈ range L, C i j) + C L i := by
      rw [sum_range_succ,hs i L]
    rw [sum_range_succ,sum_range_succ (f:=C L)]
    conv_rhs => rw [sum_range_succ]
    rw [sum_congr (s₁:=range L) rfl (fun i _ => he i),sum_add_distrib]
    linear_combination ih

variable {G : Type} [Fintype G] (C : ℕ → G → ℕ → G → ℝ) (k : ℕ → ℕ)

def levelCost (m : ℕ) :=
  ((k m:ℝ)^2/2) * (∑ σ, ∑ τ, C m σ m τ) +
    (k m:ℝ) * ∑ σ, ∑ i : Fin m, ∑ τ, (k i.val:ℝ) * C m σ i.val τ

def pairCost (m i : ℕ) := (k m:ℝ) * ∑ σ, ∑ τ, (k i:ℝ) * C m σ i τ

theorem levelCost_eq (m : ℕ) :
    levelCost C k m = pairCost C k m m / 2 + ∑ i ∈ range m, pairCost C k m i := by
  unfold levelCost pairCost
  congr 1
  · simp only [← mul_sum]
    ring
  · rw [← mul_sum]
    congr 1
    rw [sum_comm]
    exact Fin.sum_univ_eq_sum_range (fun i => ∑ σ, ∑ τ, (k i:ℝ) * C m σ i τ) m

theorem all_levels (L : ℕ) (hs : ∀ m σ i τ, C m σ i τ = C i τ m σ) :
    contact (fun x y : Fin L × G => C x.1.val x.2 y.1.val y.2) (fun x => (k x.1.val:ℝ)) =
      ∑ m ∈ range L, levelCost C k m := by
  have hs' : ∀ m i, pairCost C k m i = pairCost C k i m := by
    intro m i
    simp only [pairCost,← mul_sum]
    rw [sum_comm]
    have he : (∑ τ, ∑ σ, C m σ i τ) = ∑ τ, ∑ σ, C i τ m σ :=
      sum_congr rfl fun τ _ => sum_congr rfl fun σ _ => hs m σ i τ
    rw [he]
    ring
  simp only [levelCost_eq]
  rw [← lower_triangle _ _ hs',contact,contactForm,← Fin.sum_univ_eq_sum_range]
  simp only [Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [pairCost,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun σ _ =>
    sum_congr rfl fun τ _ => by ring

end
end Erdos137.Price
#print axioms Erdos137.Price.all_levels
