import ShiftBernTail

namespace Erdos137.Shift
open Real MeasureTheory Filter Set
open scoped Classical Topology Interval
noncomputable section

structure JumpTest where
  I : Type
  pos : I → ℝ
  coeff : I → ℝ
  positive : ∀ i, 0 < pos i
  finite : ∀ R, {i | pos i ≤ R}.Finite
  small : Summable (fun i => |coeff i| / pos i ^ 2)

namespace JumpTest
variable (J : JumpTest)

def trunc (X : ℝ) : Finset J.I := (J.finite X).toFinset
def eval (x : ℝ) := ∑ i ∈ J.trunc x, J.coeff i

@[simp] theorem mem_trunc {X : ℝ} {i : J.I} : i ∈ J.trunc X ↔ J.pos i ≤ X :=
  Set.Finite.mem_toFinset _

theorem eval_eq {x X : ℝ} (hx : x ≤ X) :
    J.eval x = ∑ i ∈ J.trunc X, if J.pos i ≤ x then J.coeff i else 0 := by
  rw [eval,← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,mem_trunc]
  exact ⟨fun h => ⟨h.trans hx,h⟩,And.right⟩

def slice (i : J.I) (g : ℝ → ℝ) :=
  (Ici (J.pos i)).indicator (fun t => J.coeff i * (g t/t^2))

theorem expand {x X : ℝ} (hx : x ≤ X) (g : ℝ → ℝ) :
    J.eval x * g x / x^2 = ∑ i ∈ J.trunc X, J.slice i g x := by
  rw [J.eval_eq hx,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [slice,indicator,mem_Ici]
  split <;> ring

theorem slice_int (i : J.I) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (J.slice i g) volume a b := by
  have hc : ContinuousOn (fun t : ℝ => (t^2)⁻¹) [[a,b]] := by
    rw [uIcc_of_le hab]
    exact (continuous_id.pow 2).continuousOn.inv₀ fun x hx => (pow_pos (ha.trans_le hx.1) 2).ne'
  have hi : IntervalIntegrable (fun t => J.coeff i * (g t/t^2)) volume a b := by
    simp_rw [div_eq_mul_inv]
    exact (hg.mul_continuousOn hc).const_mul _
  exact intervalIntegrable_iff.mpr (hi.def'.indicator measurableSet_Ici)

theorem slice_val (i : J.I) {a X : ℝ} (haX : a ≤ X) (g : ℝ → ℝ → ℝ) :
    (∫ t in a..X, J.slice i (g X) t) = J.coeff i * above g (max a (J.pos i)) X := by
  rw [intervalIntegral.integral_of_le haX,← integral_Icc_eq_integral_Ioc]
  unfold slice
  rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  have he : Ici (J.pos i) ∩ Icc a X = Icc (max a (J.pos i)) X := by
    ext t
    exact ⟨fun h => ⟨max_le h.2.1 h.1,h.2.2⟩,fun h =>
      ⟨(max_le_iff.mp h.1).2,(max_le_iff.mp h.1).1,h.2⟩⟩
  rw [he,above]
  split
  next h =>
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_const_mul]
  next h => simp [Icc_eq_empty_of_lt (lt_of_not_ge h)]

variable {f : ℝ → ℝ → ℝ} {C a : ℝ}

theorem weighted_eq (h : WeakNull f C) (ha : 0 < a) {X : ℝ} (hX : a ≤ X) :
    (∫ t in a..X, J.eval t * f X t / t^2) =
      ∑' i, J.coeff i * above f (max a (J.pos i)) X := by
  rw [tsum_eq_sum (s:=J.trunc X) (fun i hi => by
    have hn : ¬ max a (J.pos i) ≤ X := fun hl => hi (J.mem_trunc.mpr (max_le_iff.mp hl).2)
    simp [above,hn])]
  trans ∫ t in a..X, ∑ i ∈ J.trunc X, J.slice i (f X) t
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hX] at ht
    exact J.expand ht.2 _
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    J.slice_int i ha hX (h.int _ (ha.le.trans hX) _ _ ha hX)]
  exact Finset.sum_congr rfl fun i _ => J.slice_val i hX f

theorem weighted_limit (h : WeakNull f C) (ha : 0 < a) :
    Tendsto (fun X => ∫ t in a..X, J.eval t * f X t / t^2) atTop (𝓝 0) := by
  have hg : Tendsto (fun X => ∑' i, J.coeff i * above f (max a (J.pos i)) X)
      atTop (𝓝 (∑' _i : J.I, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (J.small.mul_left C) ?_ ?_
    · intro i
      simpa only [mul_zero] using (h.above_limit (lt_max_of_lt_left ha :
        0 < max a (J.pos i))).const_mul (J.coeff i)
    · filter_upwards with X i
      rw [norm_mul,Real.norm_eq_abs (J.coeff i)]
      apply (mul_le_mul_of_nonneg_left (h.above_bound (lt_max_of_lt_left ha) X)
        (abs_nonneg (J.coeff i))).trans
      rw [← mul_div_assoc,← mul_div_assoc,mul_comm (|J.coeff i|)]
      exact div_le_div_of_nonneg_left (mul_nonneg h.nonneg (abs_nonneg _))
        (pow_pos (J.positive i) _) (pow_le_pow_left₀ (J.positive i).le (le_max_right ..) _)
  rw [tsum_zero] at hg
  exact hg.congr' ((eventually_ge_atTop a).mono fun _ hX => (J.weighted_eq h ha hX).symm)

end JumpTest
end
end Erdos137.Shift
#print axioms Erdos137.Shift.JumpTest.weighted_limit
