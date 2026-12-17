import ShiftStirling
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Erdos137.Shift
open Real Finset MeasureTheory
noncomputable section

theorem floor_weight {a X : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hX : a ≤ X)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a X) :
    (∫ u in a..X, (⌊u⌋₊:ℝ)*f u) = ∑ i ∈ Ioc 0 ⌊X⌋₊, ∫ u in (i:ℝ)..X, f u := by
  let g := fun i : ℕ => (Set.Ici (i:ℝ)).indicator f
  have hi (i : ℕ) (_ : i ∈ Ioc 0 ⌊X⌋₊) : IntervalIntegrable (g i) volume a X :=
    ⟨hf.1.indicator measurableSet_Ici,hf.2.indicator measurableSet_Ici⟩
  trans ∫ u in a..X, ∑ i ∈ Ioc 0 ⌊X⌋₊, g i u
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hX] at hu
    have he : (Ioc 0 ⌊X⌋₊).filter (fun i : ℕ => (i:ℝ) ≤ u) = Ioc 0 ⌊u⌋₊ := by
      ext i
      rw [mem_filter,mem_Ioc,mem_Ioc,← Nat.le_floor_iff (ha.le.trans hu.1)]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (Nat.floor_mono hu.2)⟩,h.2⟩⟩
    change _ = ∑ i ∈ Ioc 0 ⌊X⌋₊, if (i:ℝ) ≤ u then f u else 0
    rw [← sum_filter,he,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  rw [intervalIntegral.integral_finsetSum hi]
  refine sum_congr rfl fun i hi => ?_
  have h1 := ha'.trans (show (1:ℝ) ≤ i by exact_mod_cast (mem_Ioc.mp hi).1)
  have h2 := (Nat.le_floor_iff (ha.le.trans hX)).mp (mem_Ioc.mp hi).2
  have he : Set.Ici (i:ℝ) ∩ Set.Icc a X = Set.Icc (i:ℝ) X := by
    ext u
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h1.trans h.1,h.2⟩⟩
  unfold g
  rw [intervalIntegral.integral_of_le hX,← integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,he,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h2]

lemma log_factorial (n : ℕ) : (∑ i ∈ Ioc 0 n, log (i:ℝ)) = log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n),ih,Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'),add_comm]

lemma inv_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ t in x..y, 1/t^2) = 1/x - 1/y := by
  have hp (t : ℝ) (ht : t ∈ Set.uIcc x y) : t ≠ 0 := ((lt_min hx hy).trans_le ht.1).ne'
  have h (t : ℝ) (ht : t ∈ Set.uIcc x y) : HasDerivAt (fun z : ℝ => -z⁻¹) (1/t^2) t := by
    simpa only [neg_div,neg_neg] using! ((hasDerivAt_id' t).inv (hp t ht)).neg
  have hc : ContinuousOn (fun t : ℝ => 1/t^2) (Set.uIcc x y) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (hp t ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hc.intervalIntegrable,one_div,one_div]
  ring


theorem baseB_integral {a X : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hX : a ≤ X) :
    (∫ u in a..X, (⌊u⌋₊:ℝ)/u) = baseB X := by
  have hp := ha.trans_le hX
  have hi : ContinuousOn (fun u => (1:ℝ)/u) (Set.uIcc a X) :=
    continuousOn_const.div continuousOn_id (fun _ h => ((lt_min ha hp).trans_le h.1).ne')
  simp_rw [show ∀ u : ℝ, (⌊u⌋₊:ℝ)/u = (⌊u⌋₊:ℝ)*(1/u) by intro u; ring]
  rw [floor_weight ha ha' hX hi.intervalIntegrable]
  trans ∑ i ∈ Ioc 0 ⌊X⌋₊, (log X - log (i:ℝ))
  · refine sum_congr rfl fun i h => ?_
    have hi : (0:ℝ) < i := by exact_mod_cast (mem_Ioc.mp h).1
    rw [integral_one_div_of_pos hi hp,Real.log_div hp.ne' hi.ne']
  rw [sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,log_factorial]
  rfl

theorem baseR_integral {a X : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hX : a ≤ X) :
    (∫ u in a..X, (⌊u⌋₊:ℝ)/u^2) = baseR X := by
  have hp := ha.trans_le hX
  have hi : ContinuousOn (fun u => (1:ℝ)/u^2) (Set.uIcc a X) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun _ h => pow_ne_zero 2 ((lt_min ha hp).trans_le h.1).ne')
  simp_rw [show ∀ u : ℝ, (⌊u⌋₊:ℝ)/u^2 = (⌊u⌋₊:ℝ)*(1/u^2) by intro u; ring]
  rw [floor_weight ha ha' hX hi.intervalIntegrable]
  trans ∑ i ∈ Ioc 0 ⌊X⌋₊, (1/(i:ℝ) - 1/X)
  · exact sum_congr rfl fun _ h => inv_integral (by exact_mod_cast (mem_Ioc.mp h).1) hp
  rw [sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,baseR,harm_sum]
  ring

end
end Erdos137.Shift
#print axioms Erdos137.Shift.baseB_integral
#print axioms Erdos137.Shift.baseR_integral
