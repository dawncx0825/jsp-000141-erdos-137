import JSP300.PointNorm

namespace Erdos364.Stability
open NumberField Real Finset Score
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {r q a : K}

def rowLog (n : ℕ) (r q a : K) (v : InfinitePlace K) :=
  log (v a) + log (v (form r q))/2 + splitHeight n

def rowMean (n : ℕ) (r q a : K) :=
  (∑ v : InfinitePlace K, (v.mult:ℝ)*rowLog n r q a v)/degree K

theorem row_delta (v : FinitePlace K) (hr : r^2 = 3)
    (hu : form r q ≠ 0) (hint : IsIntegral ℤ (form r q)⁻¹) (ha : a ≠ 0) :
    delta v a (a*q) = -log (v a) + (-log (v (form r q)))/2 := by
  have hp := (FinitePlace.pos_iff (w:=v)).mpr ha
  have hm : max (v a) (v a * v q) = v a * max 1 (v q) := by
    rw [mul_max_of_nonneg _ _ hp.le,mul_one]
  have h1 : 0 < max 1 (v q) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [delta,map_mul,hm,log_mul hp.ne' h1.ne',finite_form v hr hu hint,log_pow]
  push_cast
  ring

theorem row_identity (n : ℕ) (hr : r^2 = 3)
    (hu : form r q ≠ 0) (hint : IsIntegral ℤ (form r q)⁻¹) (ha : a ≠ 0)
    (s : Finset (FinitePlace K)) (hs : places a ha ⊆ s) (ht : places (form r q) hu ⊆ s) :
    (∑ v ∈ s, delta v a (a*q)/degree K) = rowMean n r q a - splitHeight n := by
  have hsum : rowMean n r q a = (arch a + arch (form r q)/2)/degree K + splitHeight n := by
    unfold rowMean rowLog
    simp_rw [mul_add,← mul_div_assoc]
    rw [sum_add_distrib,sum_add_distrib,← sum_div,← sum_mul,← Nat.cast_sum,
      InfinitePlace.sum_mult_eq]
    change (arch a + arch (form r q) / 2 + degree K*splitHeight n) / degree K = _
    rw [add_div,mul_div_cancel_left₀ _ deg_pos.ne']
  simp_rw [row_delta _ hr hu hint ha]
  rw [← sum_div,sum_add_distrib,← sum_div,product_log ha s hs,product_log hu s ht,
    hsum,add_sub_cancel_right]

theorem balanced_mean {ε L : ℝ} (h : ∀ v : InfinitePlace K, |rowLog n r q a v-L| < ε) :
    L-ε ≤ rowMean n r q a ∧ rowMean n r q a ≤ L+ε := by
  have hc (c : ℝ) : (∑ v : InfinitePlace K, (v.mult:ℝ)*c) = c*degree K := by
    rw [← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq,mul_comm]
    rfl
  rw [rowMean,le_div_iff₀ deg_pos,div_le_iff₀ deg_pos,← hc,← hc]
  constructor
  · apply sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [(abs_lt.mp (h v)).1]
  · apply sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [(abs_lt.mp (h v)).2]

theorem balanced_row (n : ℕ) (hr : r^2 = 3)
    (hu : form r q ≠ 0) (hint : IsIntegral ℤ (form r q)⁻¹) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ (a : K) (L : ℝ) (ha : a ≠ 0), IsIntegral ℤ a ∧ IsIntegral ℤ (a*q) ∧ B < L ∧
      (∀ v : InfinitePlace K, |rowLog n r q a v-L| < ε) ∧
      ∀ s : Finset (FinitePlace K), places a ha ⊆ s → places (form r q) hu ⊆ s →
        L-ε-splitHeight n ≤ ∑ v ∈ s, delta v a (a*q)/degree K := by
  obtain ⟨a,L,ha,hia,hiq,hL,h⟩ := integral_logs q
    (fun v => -(log (v (form r q))/2+splitHeight n)) hε B
  have hb (v : InfinitePlace K) : |rowLog n r q a v-L| < ε := by
    convert h v using 2
    unfold rowLog
    ring
  refine ⟨a,L,ha,hia,hiq,hL,hb,fun s hs ht => ?_⟩
  rw [row_identity n hr hu hint ha s hs ht]
  exact sub_le_sub (balanced_mean hb).1 le_rfl

end
end Erdos364.Stability
