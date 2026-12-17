import ShiftBernInterval

namespace Erdos137.Shift
open Real MeasureTheory Filter Finset
open scoped ArithmeticFunction Topology Interval
noncomputable section

def sawCut (A B X t : ℝ) :=
  ∑ n ∈ Ioc 0 ⌊X/t⌋₊, Λ n / n * saw (n*(A*t+B))

private def sawSlice (A B X : ℝ) (n : ℕ) :=
  Set.indicator {t | t ≤ X/n} (fun t => Λ n / n * saw (n*(A*t+B)))

private theorem sawCut_eq {X a t : ℝ} (hX : 0 ≤ X) (ha : 0 < a) (ht : a ≤ t)
    (A B : ℝ) : sawCut A B X t =
    ∑ n ∈ Ioc 0 ⌊X/a⌋₊, sawSlice A B X n t := by
  have ht' := ha.trans_le ht
  have he : (Ioc 0 ⌊X/a⌋₊).filter (fun n : ℕ => t ≤ X/n) = Ioc 0 ⌊X/t⌋₊ := by
    ext n
    rw [mem_filter,mem_Ioc,mem_Ioc]
    by_cases hn : 0 < n
    · rw [le_div_iff₀ (by positivity : (0:ℝ) < n),mul_comm t,
        ← le_div_iff₀ ht',← Nat.le_floor_iff (div_nonneg hX ht'.le)]
      exact ⟨fun h => ⟨hn,h.2⟩,fun h =>
        ⟨⟨hn,h.2.trans (Nat.floor_mono (div_le_div_of_nonneg_left hX ha ht))⟩,h.2⟩⟩
    · simp [hn]
  rw [sawCut,← he,sum_filter]
  rfl

private theorem slice_int {A : ℝ} (hA : 0 < A) (B X : ℝ) (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (sawSlice A B X n) volume a b := by
  have hm : Monotone (fun t : ℝ => n*(A*t+B)) := by
    intro x y h
    dsimp only
    gcongr
  have hf : Monotone (fun t : ℝ => (⌊n*(A*t+B)⌋:ℝ)) :=
    fun _ _ h => Int.cast_le.mpr (Int.floor_mono (hm h))
  have hi : IntervalIntegrable (fun t : ℝ => Λ n / n * saw (n*(A*t+B))) volume a b :=
    ((hm.intervalIntegrable.sub hf.intervalIntegrable).sub intervalIntegrable_const).const_mul _
  exact intervalIntegrable_iff.mpr (hi.def'.indicator measurableSet_Iic)

private theorem integral_left {a b c : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ t in a..b, Set.indicator {s | s ≤ c} g t) = ∫ t in a..max a (min b c), g t := by
  rcases lt_or_ge c a with h | h
  · rw [max_eq_left ((min_le_right b c).trans h.le),intervalIntegral.integral_same]
    apply intervalIntegral.integral_zero_ae
    filter_upwards with t ht
    rw [Set.uIoc_of_le hab] at ht
    exact Set.indicator_of_notMem (show t ∉ {s | s ≤ c} from (h.trans ht.1).not_ge) g
  rcases le_total c b with hc | hc
  · rw [min_eq_right hc,max_eq_right h]
    exact intervalIntegral.integral_indicator ⟨h,hc⟩
  · rw [min_eq_left hc,max_eq_right hab]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact Set.indicator_of_mem (show t ∈ {s | s ≤ c} from ht.2.trans hc) g

theorem sawCut_int {A a b X : ℝ} (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b)
    (hX : 0 ≤ X) (B : ℝ) :
    IntervalIntegrable (sawCut A B X) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hi : IntegrableOn (fun t => ∑ n ∈ Ioc 0 ⌊X/a⌋₊, sawSlice A B X n t) (Set.Ioc a b) :=
    integrable_finsetSum _ fun n _ => (slice_int hA B X n a b).1
  apply hi.congr_fun _ measurableSet_Ioc
  exact fun _ h => (sawCut_eq hX ha h.1.le A B).symm

theorem sawCut_integral {A a b X : ℝ} (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b)
    (hX : 0 ≤ X) (B : ℝ) :
    (∫ t in a..b, sawCut A B X t) =
      ∑' n : ℕ, sawTerm A B a (max a (min b (X/n))) n := by
  rw [sawTerm_finite ha X]
  trans ∫ t in a..b, ∑ n ∈ Ioc 0 ⌊X/a⌋₊, sawSlice A B X n t
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact sawCut_eq hX ha ht.1 A B
  rw [intervalIntegral.integral_finsetSum (fun n _ => slice_int hA B X n a b)]
  refine sum_congr rfl fun n _ => ?_
  unfold sawSlice sawTerm
  rw [integral_left hab,intervalIntegral.integral_const_mul]

theorem sawCut_limit {A : ℝ} (hA : 0 < A) (B : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun X : ℝ => ∫ t in a..b, sawCut A B X t)
      atTop (𝓝 ((logCosPrimitive (A*b+B) - logCosPrimitive (A*a+B))/A)) := by
  apply (sawTerm_limit hA B hab).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with X hX
  exact (sawCut_integral hA ha hab hX B).symm

end
end Erdos137.Shift
#print axioms Erdos137.Shift.sawCut_limit
