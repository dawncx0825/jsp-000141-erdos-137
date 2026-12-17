import ArchStep

namespace Erdos137.Trace
open MeasureTheory Real FourierTransform Filter Topology Finset
open scoped ComplexConjugate
noncomputable section

variable {ι : Type*}

def archForm (s : Finset ι) (l r f : ι → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, f i * f j * stepCost (l i) (r i) (l j) (r j)

def stepTransform (s : Finset ι) (l r f : ι → ℝ) (t : ℝ) :=
  ∑ i ∈ s, (f i:ℂ) * stepWave (l i) (r i) t

theorem arch_integral (s : Finset ι) (l r f : ι → ℝ)
    (hl : ∀ i ∈ s, 0 < l i) (hr : ∀ i ∈ s, 0 < r i) :
    (∫ t, multiplier t * stepTransform s l r f t * conj (stepTransform s l r f t)) =
      (archForm s l r f:ℂ) := by
  let H := fun i j t => ((f i * f j:ℝ):ℂ) * stepPair (l i) (r i) (l j) (r j) t
  have hi (i : ι) (h : i ∈ s) (j : ι) (k : j ∈ s) : Integrable (H i j) :=
    (step_integral (hl i h) (hr i h) (hl j k) (hr j k)).1.const_mul _
  have he (t : ℝ) : multiplier t * stepTransform s l r f t * conj (stepTransform s l r f t) =
      ∑ i ∈ s, ∑ j ∈ s, H i j t := by
    unfold stepTransform
    conv_lhs => lhs; rw [mul_sum]
    rw [map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [H,stepPair,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [integral_finsetSum s (fun i h => integrable_finsetSum s (hi i h))]
  unfold archForm
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun i h => ?_
  rw [integral_finsetSum s (hi i h),Complex.ofReal_sum]
  refine sum_congr rfl fun j k => ?_
  unfold H
  rw [integral_const_mul,(step_integral (hl i h) (hr i h) (hl j k) (hr j k)).2,
    Complex.ofReal_mul (f i * f j)]

lemma wave_inv {a : ℝ} (ha : 0 < a) (t : ℝ) :
    wave a⁻¹ 0 t = (a:ℂ)^(-vertical t)/vertical t := by
  rw [wave,Complex.ofReal_zero,add_zero,Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (inv_pos.mpr ha).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log (inv_pos.mpr ha).le,← Complex.ofReal_log ha.le,Real.log_inv,
    Complex.ofReal_neg,neg_mul,mul_neg]

def lower (k : ℕ) := ((k:ℝ)+1)⁻¹
def upper (k : ℕ) := (k:ℝ)⁻¹
def weight (k : ℕ) := ((k%9:ℕ):ℝ)

lemma wave_step {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    IntervalIntegrable (cutRow t) volume (k:ℝ) ((k+1:ℕ):ℝ) ∧
    (∫ u in (k:ℝ)..((k+1:ℕ):ℝ), cutRow t u) =
      (weight k:ℂ) * stepWave (lower k) (upper k) t := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  push_cast
  have he : Set.EqOn (cutRow t) (fun u : ℝ => (u:ℂ)^(-vertical t - 1)*((k%9:ℕ):ℂ))
      (Set.uIoo (k:ℝ) (k+1)) := by
    rw [Set.uIoo_of_le (by linarith)]
    intro u hu
    simp only [cutRow,traceF_eq,Relative.carry_slice k ⟨hu.1.le,hu.2⟩]
  have hn : -vertical t - 1 ≠ -1 := by
    have hv := vertical_ne t (le_refl 0)
    simp only [Complex.ofReal_zero,add_zero] at hv
    intro h
    apply hv
    linear_combination -h
  have h0 : (0:ℝ) ∉ Set.uIcc (k:ℝ) (k+1) := Set.notMem_uIcc_of_lt hp (by linarith)
  constructor
  · apply (intervalIntegrable_congr_uIoo he).mpr
    exact (intervalIntegral.intervalIntegrable_cpow (Or.inr h0)).mul_const _
  rw [intervalIntegral.integral_congr_uIoo he,intervalIntegral.integral_mul_const,
    integral_cpow (Or.inr ⟨hn,h0⟩),sub_add_cancel,stepWave,lower,upper,wave_inv hp,
    wave_inv (by positivity),weight]
  simp only [Complex.ofReal_natCast]
  ring

theorem cut_transform {X : ℕ} (hX : 1 ≤ X) (t : ℝ) :
    𝓕 (line (cut X)) t = stepTransform (Ico 1 X) lower upper weight t := by
  have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a:=fun i => (i:ℝ)) hX (fun j hj => (wave_step (k:=j) hj.1 t).1)
  rw [Nat.cast_one] at h
  rw [cut_row_integral hX,← h]
  exact sum_congr rfl fun j hj => (wave_step (mem_Ico.mp hj).1 t).2

theorem cut_formula {X : ℕ} (hX : 1 ≤ X) :
    (∫ t, spectralCut X t).re = archForm (Ico 1 X) lower upper weight := by
  unfold spectralCut
  simp_rw [cut_transform hX]
  rw [arch_integral,Complex.ofReal_re]
  · intro i hi; unfold lower; positivity
  · intro i hi; unfold upper
    exact inv_pos.mpr (by exact_mod_cast (mem_Ico.mp hi).1)

end
end Erdos137.Trace
#print axioms Erdos137.Trace.arch_integral
#print axioms Erdos137.Trace.cut_formula
