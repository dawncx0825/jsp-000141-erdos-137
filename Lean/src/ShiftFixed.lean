import ShiftProbe
import ShiftBilin

namespace Erdos137.Shift.Band
open Erdos137.Relative Real Finset Pair MeasureTheory
noncomputable section
variable {X : ℕ} {Y : ℝ}

theorem fixed_ends (v : Cell X → ℝ) (f : ℝ → ℝ) (hy : (X:ℝ) ≤ Y) :
    (fixed v).ends 1 Y f = ∑ s, v s * (f (left s)⁻¹ - f (right s)⁻¹) := by
  have ht : (fixed v).trunc Y = (univ : Finset (Bool × Cell X)) := by
    refine Finset.eq_univ_of_forall (α := Bool × Cell X) ?_
    intro z
    refine ((fixed v).mem_trunc (i := z) (X := Y)).mpr ?_
    change point z ≤ Y
    obtain ⟨_,h1,h2⟩ := bounds z.2
    unfold point
    split <;> linarith
  rw [JumpTest.ends,ht]
  change (∑ z : Bool × Cell X, coeff v z * (f (max 1 (point z))⁻¹ - f Y⁻¹)) = _
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  obtain ⟨h1,h2,_⟩ := bounds s
  simp only [coeff,point,ite_true,Bool.false_eq_true,ite_false,
    max_eq_right h1,max_eq_right (h1.trans h2)]
  ring

def compact (X : ℝ) (J : JumpTest) : Prop :=
  (∀ u, 0 < u → (u < 1 ∨ X ≤ u) → J.eval u = 0) ∧
  (∀ Y, X ≤ Y → ∀ f, J.ends 1 Y f = J.ends 1 X f)

theorem compact_fixed (v : Cell X → ℝ) : compact X (fixed v) := by
  refine ⟨fun _ hu h => fixed_outside v hu h,fun Y hy f => ?_⟩
  rw [fixed_ends v f hy,fixed_ends v f le_rfl]

variable {x : ℝ} {J T : JumpTest}

theorem compact.kernel_eq (hj : compact x J) (ht : compact x T)
    (hy : x ≤ Y) (K : ℝ → ℝ → ℝ) :
    kernel 1 Y K J T = kernel 1 x K J T := by
  rw [kernel,kernel,hj.2 Y hy]
  simp_rw [ht.2 Y hy]

theorem compact.integral_eq (hj : compact x J) (hx : 1 ≤ x) (hy : x ≤ Y) (f : ℝ → ℝ) :
    (∫ u in (1:ℝ)..Y, J.eval u / f u) = ∫ u in (1:ℝ)..x, J.eval u / f u := by
  rw [intervalIntegral.integral_of_le (hx.trans hy),intervalIntegral.integral_of_le hx,
    ← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with u
  by_cases h : u ≤ x
  · by_cases h1 : 1 < u
    · rw [Set.indicator_of_mem (show u ∈ Set.Ioc 1 Y from ⟨h1,h.trans hy⟩),
        Set.indicator_of_mem (show u ∈ Set.Ioc 1 x from ⟨h1,h⟩)]
    simp [Set.indicator,Set.mem_Ioc,h1]
  have hh := hj.1 u (zero_lt_one.trans (hx.trans_lt (lt_of_not_ge h))) (.inr (le_of_not_ge h))
  simp [Set.indicator,hh]

theorem compact.scale (hj : compact x J) (d : ℝ) : compact x (JumpTest.scale d J) := by
  refine ⟨fun u hu h => ?_,fun Y hy f => ?_⟩
  · rw [JumpTest.scale_eval,hj.1 u hu h,mul_zero]
  rw [JumpTest.scale_ends,JumpTest.scale_ends,hj.2 Y hy]

theorem compact.sum {ι : Type*} (s : Finset ι) (q : ι → JumpTest)
    (h : ∀ i ∈ s, compact x (q i)) : compact x (JumpTest.sum s q) := by
  refine ⟨fun u hu hh => ?_,fun Y hy f => ?_⟩
  · rw [JumpTest.sum_eval]
    exact sum_eq_zero fun i hi => (h i hi).1 u hu hh
  rw [JumpTest.sum_ends,JumpTest.sum_ends]
  exact sum_congr rfl fun i hi => (h i hi).2 Y hy f

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.compact_fixed
#print axioms Erdos137.Shift.Band.compact.integral_eq
