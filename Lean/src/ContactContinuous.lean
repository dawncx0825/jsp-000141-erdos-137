import ContactGain
import LocalVolume

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets
open scoped Interval
noncomputable section

def rowSize (u x : ℝ) := max (exp (-(x/2))) (u * exp (x/2))

def firstValue (u x : ℝ) := -log (rowSize u x)
def secondValue (u b x : ℝ) := -log (max (rowSize u x ^ 2) b)

lemma rowSize_pos (u x : ℝ) : 0 < rowSize u x :=
  lt_of_lt_of_le (exp_pos _) (le_max_left _ _)

lemma firstValue_cont (u : ℝ) : Continuous (firstValue u) :=
  ((show Continuous (rowSize u) by unfold rowSize; fun_prop).log
    (fun x => (rowSize_pos u x).ne')).neg

lemma secondValue_cont (u b : ℝ) : Continuous (secondValue u b) :=
  ((show Continuous (fun x => max (rowSize u x ^ 2) b) by unfold rowSize; fun_prop).log
    (fun x => (lt_of_lt_of_le (pow_pos (rowSize_pos u x) 2) (le_max_left _ b)).ne')).neg

lemma first_bound {u c : ℝ} (hu : u ≤ exp (-c)) (x : ℝ) :
    min (x/2) (c-x/2) ≤ firstValue u x := by
  have hm : rowSize u x ≤ exp (-min (x/2) (c-x/2)) := by
    refine max_le (exp_le_exp.mpr (neg_le_neg (min_le_left _ _))) ?_
    apply (mul_le_mul_of_nonneg_right hu (exp_pos (x/2)).le).trans
    rw [← exp_add,exp_le_exp]
    linarith [min_le_right (x/2) (c-x/2)]
  have he := log_le_log (rowSize_pos ..) hm
  rw [log_exp] at he
  simpa only [neg_neg,firstValue] using neg_le_neg he

lemma second_bound {u c b d : ℝ} (hu : u ≤ exp (-c)) (hb : b ≤ exp (-d)) (x : ℝ) :
    min x (min d (2*c-x)) ≤ secondValue u b x := by
  have h1 := min_le_left x (min d (2*c-x))
  have h2 := (min_le_right x (min d (2*c-x))).trans (min_le_left _ _)
  have h3 := (min_le_right x (min d (2*c-x))).trans (min_le_right _ _)
  have hm : max (rowSize u x ^ 2) b ≤ exp (-min x (min d (2*c-x))) := by
    apply max_le _ (hb.trans (exp_le_exp.mpr (neg_le_neg h2)))
    rw [← log_le_log_iff (pow_pos (rowSize_pos ..) 2) (exp_pos _),log_pow,log_exp]
    have h := first_bound hu x
    unfold firstValue at h
    push_cast
    rcases le_total (x/2) (c-x/2) with hh|hh
    · rw [min_eq_left hh] at h; linarith
    · rw [min_eq_right hh] at h; linarith
  have he := log_le_log (lt_of_lt_of_le (pow_pos (rowSize_pos ..) 2) (le_max_left _ b)) hm
  rw [log_exp] at he
  simpa only [neg_neg,secondValue] using neg_le_neg he

def realizedVolume (u b w : ℝ) :=
  (∫ t in (3/25:ℝ)..3/10, firstValue u (w/t)) +
  (∫ t in (3/10:ℝ)..1, secondValue u b (w/t))

theorem realizedVolume_ge {u c b d : ℝ} (hu : u ≤ exp (-c)) (hb : b ≤ exp (-d)) (w : ℝ) :
    pivotVolume c d w ≤ realizedVolume u b w := by
  have cont {a z : ℝ} (ha : 0 < a) (hz : 0 < z) (v : ℝ) :
      ContinuousOn (fun t => v/t) [[a,z]] :=
    continuousOn_const.div continuousOn_id
      (fun _ ht => ne_of_mem_of_not_mem ht (Set.notMem_uIcc_of_lt ha hz))
  unfold pivotVolume realizedVolume
  apply add_le_add
  · apply intervalIntegral.integral_mono_on (by norm_num)
      (((cont (by norm_num) (by norm_num) (w/2)).inf
        (continuousOn_const.sub (cont (by norm_num) (by norm_num) (w/2)))).intervalIntegrable)
      ((firstValue_cont u).comp_continuousOn (cont (by norm_num) (by norm_num) w)).intervalIntegrable
    intro t _
    have h := first_bound hu (w/t)
    rw [show w/t/2 = w/2/t by ring] at h
    exact h
  · apply intervalIntegral.integral_mono_on (by norm_num)
      (((cont (by norm_num) (by norm_num) w).inf
        (continuousOn_const.inf (continuousOn_const.sub
          (cont (by norm_num) (by norm_num) w)))).intervalIntegrable)
      ((secondValue_cont u b).comp_continuousOn (cont (by norm_num) (by norm_num) w)).intervalIntegrable
    intro t _
    exact second_bound hu hb (w/t)

end
end Erdos137.Relative
#print axioms Erdos137.Relative.realizedVolume_ge
