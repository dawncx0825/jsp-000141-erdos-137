import PriceLocalBatch
namespace Erdos137.Price
open NumberField Finset Erdos137.Up OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {α : Type} [Fintype α]
  (v : FinPlace E) (r : ℕ) (t : ℝ) (V : α → Actual E)

theorem gap_bound (p : Mesh v.resPrime.val) (τ : ↥p.s → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (s : ℕ) (h : ℝ), c * |natDepth v.resPrime s| ≤ h →
      ∀ j i k, marks v r t (τ j) (V i) k * (natDepth v.resPrime s /
        (v.resPrime.val:ℝ)^k.1.val) ≤ (p.band j).lo * h := by
  let g : ↥p.s × α × Branch E r → ℝ := fun x => marks v r t (τ x.1) (V x.2.1) x.2.2
  have hn (i) (_ : i ∈ univ) : 0 ≤ g i := Nat.cast_nonneg _
  have hz := sum_nonneg hn
  refine ⟨_,hz,fun s h hh j i k => ?_⟩
  have hp : (1:ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.prop.one_lt.le
  have hw : natDepth v.resPrime s / (v.resPrime.val:ℝ)^k.1.val ≤ |natDepth v.resPrime s| :=
    (div_le_iff₀ (one_pos.trans_le (one_le_pow₀ hp))).mpr
      ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hp)))
  have hm := single_le_sum hn (mem_univ (j,i,k))
  exact ((mul_le_mul_of_nonneg_left hw (hn _ (mem_univ (j,i,k)))).trans
    (mul_le_mul_of_nonneg_right hm (abs_nonneg _))).trans (hh.trans (le_mul_of_one_le_left
        ((mul_nonneg hz (abs_nonneg _)).trans hh) (p.ge _ j.property)))
end
end Erdos137.Price
#print axioms Erdos137.Price.gap_bound
