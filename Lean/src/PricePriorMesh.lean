import PriceLogMesh
import PriceTagged
import PriceScaled
import PricePriorMulti
namespace Erdos137.Price
open NumberField Finset MeasureTheory Erdos137.Shift Pair Erdos137.Up Real
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Classical
noncomputable section

theorem mesh_eval {p : ℝ} (m : Mesh p) {g : ℝ → ℝ} {u : ℝ} (hg : Eval (1/p) 1 g u)
    (f : ↥m.s → ℝ) (h : ∀ l, ∀ y ∈ Set.Ioo (1/(m.band l).hi) (1/(m.band l).lo), g y = f l) :
    (∑ l, (m.band l).width * f l) = u := by
  rw [← hg.val,← inv_mesh m hg.int]
  refine sum_congr rfl fun l _ => ?_
  rw [onBand]
  trans ∫ _ in 1/(m.band l).hi..1/(m.band l).lo, f l
  · rw [intervalIntegral.integral_const,smul_eq_mul,Band.width]
  exact intervalIntegral.integral_congr_Ioo_of_le
    (one_div_lt_one_div_of_lt (m.band l).pos (m.band l).lt).le (fun y hy => (h l y hy).symm)

variable {E : Type} [Field E] [NumberField E] {X : ℝ} (v : FinPlace E)
  (a : Mesh X) (m : Mesh v.resPrime.val) {r : ℕ}
  (hm : ∀ x ∈ anchors a r v.resPrime.val, 1 ≤ x → x < v.resPrime.val → x ∈ m.s)
  (V : Actual E) (hk : ∀ σ, knots 1 X (V σ) ⊆ a.s)
  (τ : ↥m.s → ℝ) (ht : ∀ l, τ l ∈ Set.Ioo (1/(m.band l).hi) (1/(m.band l).lo))

include hm hk ht in
theorem marks_eq_tag (l : ↥m.s) {y : ℝ} (hy : y ∈ Set.Ioo (1/(m.band l).hi) (1/(m.band l).lo)) :
    marks v r X y V = marks v r X (τ l) V := by
  have hp : (1:ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.prop.one_lt.le
  have hy₀ := (one_div_pos.mpr (m.band l).hi_pos).trans hy.1
  have h₁ : (m.band l).lo < 1/y := (lt_div_iff₀' hy₀).mpr ((lt_div_iff₀ (m.band l).pos).mp hy.2)
  have h₂ : 1/y < (m.band l).hi := (div_lt_iff₀' hy₀).mpr ((div_lt_iff₀ (m.band l).hi_pos).mp hy.1)
  funext j
  have he := obs_const a m hp hm V j.2 (hk j.2) l j.1 (ht l) ⟨h₁,h₂⟩
  rw [mul_one_div] at he
  exact congrArg Nat.floor he

include hm hk ht in
theorem mesh_rank (hn : ∀ σ u, 0 < u → (cutVal X σ u V : ℝ) = observe X V σ u)
    (hd : Nat.log v.resPrime.val ⌊X⌋₊ ≤ r) :
    (∑ l, (m.band l).width * markedRate v r X V (τ l)) = galRank 1 X V := by
  have hx : 1 ≤ X := (a.lt _ a.start).le.trans (a.top _ a.start)
  refine mesh_eval m (marked_eval v V hx hd hn) _ fun l y hy => ?_
  simp only [markedRate,marks_eq_tag v a m hm V hk τ ht l hy]

theorem prefix_marked (r k : ℕ) (y : ℝ) :
    prefixRate v.resPrime (activeSet (marks v r X y V)) (realSlot v) (marks v r X y V) k =
      markedRate v r X V y * (k * log v.resPrime.val) := by
  rw [prefixRate,markedRate,sum_mul]
  rw [sum_subset (subset_univ _) (fun i _ hi => by
    have hz := Nat.eq_zero_of_not_pos (fun h => hi (mem_filter.mpr ⟨mem_univ i,h⟩))
    rw [hz,Nat.cast_zero,zero_mul])]
  refine sum_congr rfl fun i _ => ?_
  simp only [realSlot]
  ring
end
end Erdos137.Price
#print axioms Erdos137.Price.mesh_rank
#print axioms Erdos137.Price.prefix_marked
