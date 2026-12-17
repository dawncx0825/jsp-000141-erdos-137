import OAI.NumberTheory.Beal.Profile.LogHaar
import Mathlib.Tactic.LinearCombination

/- S §A3. An upper estimate only needs a lower bound on the baseline by
   the chosen prefix. This avoids proving that the prefix is a maximizer.
   The endpoint neighborhoods have explicit logarithmic measure. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open Finset

def near (u l : ℝ) := Set.Icc (l / (1+u)) (l * (1+u))

def error (u l B r : ℝ) := (near u l).indicator (fun _ => B) r

theorem error_nonneg {B : ℝ} (hb : 0 ≤ B) (u l r : ℝ) : 0 ≤ error u l B r :=
  Set.indicator_nonneg (fun _ _ => hb) _

theorem clip {r l u B G x : ℝ} (hr : 0 < r) (hl : 0 < l) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (hb : 0 ≤ B) (hg : 0 ≤ G) (hgu : 2*B ≤ G*u)
    (hx : |x - G*(1-l/r)| ≤ B) :
    max 0 x ≤ (if l < r then x else 0) + error u l B r := by
  have h := abs_le.mp hx
  have hm : 0 < 1 + u := by positivity
  unfold error
  by_cases hnear : r ∈ near u l
  · rw [Set.indicator_of_mem hnear]
    split
    · rename_i hlt
      have := mul_nonneg hg (sub_nonneg.mpr ((div_le_one hr).mpr hlt.le))
      exact max_le (by linarith) (by linarith)
    · rename_i hle
      have := mul_nonpos_of_nonneg_of_nonpos hg (sub_nonpos.mpr ((one_le_div hr).mpr (le_of_not_gt hle)))
      exact max_le (by linarith) (by linarith)
  rw [Set.indicator_of_notMem hnear, add_zero]
  rcases lt_or_ge r (l/(1+u)) with hm'|hm'
  · have hu₁ : l/(1+u) ≤ l := div_le_self hl.le (by linarith)
    rw [ite_eq_right (not_lt_of_ge (hm'.le.trans hu₁))]
    have hx' : 1+u < l/r := (lt_div_iff₀ hr).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hm).mp hm')
    have := mul_le_mul_of_nonneg_left hx'.le hg
    exact max_le le_rfl (by linarith)
  · have hlt : l*(1+u) < r := lt_of_not_ge (fun h => hnear ⟨hm', h⟩)
    have hlr := (le_mul_of_one_le_right hl.le (by linarith : 1 ≤ 1+u)).trans_lt hlt
    rw [ite_eq_left hlr]
    have hl' : l/r * (1+u) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hr]
      exact hlt.le
    have hdiv : u ≤ 2 * (1-l/r) := by
      nlinarith [(div_le_one hr).mpr hlr.le]
    have := mul_le_mul_of_nonneg_left hdiv hg
    exact max_le (by linarith) le_rfl

theorem prefix_exists {n : ℕ} (l : ℕ → ℝ) (r : ℝ)
    (hl : ∀ i j, i ≤ j → j < n → l i ≤ l j) :
    ∃ m ≤ n, ∀ i < n, l i < r ↔ i < m := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    by_cases h : l n < r
    · exact ⟨n+1, le_rfl, fun i hi => iff_of_true
        ((hl i n (by omega) (by omega)).trans_lt h) hi⟩
    obtain ⟨m, hm, he⟩ := ih (fun i j hij hj => hl i j hij (by omega))
    refine ⟨m, by omega, fun i hi => ?_⟩
    by_cases h' : i = n
    · subst i
      exact iff_of_false h (by omega)
    exact he i (by omega)

theorem sum_prefix {l f : ℕ → ℝ} {m n : ℕ} {r : ℝ} (hm : m ≤ n)
    (he : ∀ i < n, l i < r ↔ i < m) :
    (∑ i ∈ range n, if l i < r then f i else 0) = ∑ i ∈ range m, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  exact ⟨fun h => (he i h.1).mp h.2, fun hi =>
    ⟨hi.trans_le hm, (he i (hi.trans_le hm)).mpr hi⟩⟩

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.clip
