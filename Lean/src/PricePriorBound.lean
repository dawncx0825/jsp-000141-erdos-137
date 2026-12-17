import PricePriorMesh
namespace Erdos137.Price
open NumberField Finset MeasureTheory Erdos137.Shift Pair Erdos137.Up Real
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Classical
noncomputable section

theorem linear_bound {ι : Type} [Fintype ι] (f g : ι → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, 0 ≤ u → ∀ i, f i + g i*u ≤ C*(1+u) := by
  let h i := |f i| + |g i|
  have hn (i) (_ : i ∈ univ) : 0 ≤ h i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨_,sum_nonneg hn,fun u hu i => ?_⟩
  have hs := single_le_sum hn (mem_univ i)
  rw [mul_add,mul_one]
  exact add_le_add (((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))).trans hs)
    (mul_le_mul_of_nonneg_right (((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))).trans hs) hu)

variable {E : Type} [Field E] [NumberField E] {X : ℝ} (v : FinPlace E)
  (a : Mesh X) (m : Mesh v.resPrime.val) (r : ℕ)
  (V : Actual E) (τ : ↥m.s → ℝ) (P : Jets.Prism v.resPrime E)

theorem prior_high :
    let b := fun l => marks v r X (τ l) V
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (t : ℝ), C*(1+k*log v.resPrime.val) ≤ t →
      ∀ l, pairs P (activeSet (b l)) (realSlot v) (b l) +
        prefixRate v.resPrime (activeSet (b l)) (realSlot v) (b l) k ≤ (m.band l).lo*t := by
  intro b
  obtain ⟨C,hC,h⟩ := linear_bound (fun l => pairs P (activeSet (b l)) (realSlot v) (b l))
    (fun l => markedRate v r X V (τ l))
  refine ⟨C,hC,fun k t ht l => ?_⟩
  have hp : 0 ≤ k * log v.resPrime.val := mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg (by exact_mod_cast v.resPrime.prop.one_lt.le))
  have ht' := (mul_nonneg hC (add_nonneg zero_le_one hp)).trans ht
  unfold b
  rw [prefix_marked]
  exact (h _ hp l).trans (ht.trans (le_mul_of_one_le_left ht' (m.ge _ l.property)))

theorem prior_partition :
    ∃ (p : Mesh v.resPrime.val) (τ : ↥p.s → ℝ),
      (∀ u ∈ anchors a r v.resPrime.val, 1 ≤ u → u < v.resPrime.val → u ∈ p.s) ∧
      ∀ i, τ i ∈ Set.Ioo (1/(p.band i).hi) (1/(p.band i).lo) := by
  obtain ⟨p,hp,_⟩ := mesh_small (show (1:ℝ) < v.resPrime.val by exact_mod_cast v.resPrime.prop.one_lt) one_pos (anchors a r v.resPrime.val)
  choose τ ht using fun i => exists_between (one_div_lt_one_div_of_lt (p.band i).pos (p.band i).lt)
  exact ⟨p,τ,hp,ht⟩
end
end Erdos137.Price
#print axioms Erdos137.Price.prior_high
#print axioms Erdos137.Price.prior_partition
