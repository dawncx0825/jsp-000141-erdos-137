import ShiftPair

namespace Erdos137.Shift.Pair
open Real Finset MeasureTheory
noncomputable section
variable {X Y : ℝ} {M : ℕ} {f g : ℕ → ℝ → ℝ}

theorem contact_stable (hx : 1 ≤ X) (hy : X ≤ Y) {w : ℝ → ℝ}
    (hw : ∀ u, 0 < u → X < u → w u = 0) (v : ℝ → ℝ) (n : ℕ) :
    contact 1 Y w v n = contact 1 X w v n := by
  rw [contact,contact,intervalIntegral.integral_of_le (hx.trans hy),intervalIntegral.integral_of_le hx,
    ← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with u
  by_cases ht : u ≤ X
  · simp [Set.indicator,Set.mem_Ioc,ht,ht.trans hy]
  · have hu := lt_of_not_ge ht
    simp [Set.indicator,hw u (zero_lt_one.trans_le (hx.trans hu.le)) hu]

theorem contact_high (hx : 1 ≤ X) {v : ℝ → ℝ}
    (hv : ∀ u, 0 < u → u < 1 → v u = 0) (w : ℝ → ℝ) {n : ℕ} (hn : X < n) :
    contact 1 X w v n = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards with u hu
  rw [Set.uIoc_of_le hx] at hu
  have hp := (zero_lt_one.trans_le hx).trans hn
  have ht := zero_lt_one.trans hu.1
  rw [hv (u/n) (by positivity) ((div_lt_one hp).mpr (hu.2.trans_lt hn)),mul_zero,zero_div]

theorem directed_stable (hx : 1 ≤ X) (hy : X ≤ Y)
    (hf : ∀ j ∈ tags M, ∀ u, 0 < u → (u < 1 ∨ X ≤ u) → f j u = 0)
    (hg : ∀ j ∈ tags M, ∀ u, 0 < u → (u < 1 ∨ X ≤ u) → g j u = 0) :
    directed 1 Y M f g = directed 1 X M f g := by
  refine sum_congr rfl fun j hj => ?_
  have he := contact_stable hx hy (fun u hu h => hf j hj u hu (Or.inr h.le))
  unfold downRow nset
  simp_rw [he,div_one]
  symm
  refine sum_subset (Ioc_subset_Ioc (le_refl _) (Nat.floor_mono hy)) ?_
  intro n hn hn'
  have hp : X < n := lt_of_not_ge fun ht => hn' (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,
    (Nat.le_floor_iff (zero_le_one.trans hx)).mpr ht⟩)
  refine sum_eq_zero fun i hi => ?_
  rw [contact_high hx (fun u hu h => hg i hi u hu (Or.inl h)) _ hp,mul_zero]

theorem polarized_stable (hx : 1 ≤ X) (hy : X ≤ Y)
    (hf : ∀ j ∈ tags M, ∀ u, 0 < u → (u < 1 ∨ X ≤ u) → f j u = 0)
    (hg : ∀ j ∈ tags M, ∀ u, 0 < u → (u < 1 ∨ X ≤ u) → g j u = 0) :
    polarized 1 Y M f g = polarized 1 X M f g := by
  rw [polarized,polarized,directed_stable hx hy hf hg,directed_stable hx hy hg hf]
  congr 2
  refine sum_congr rfl fun j hj => sum_congr rfl fun i _ => ?_
  rw [contact_stable hx hy (fun u hu h => hf j hj u hu (Or.inr h.le))]

end
end Erdos137.Shift.Pair
#print axioms Erdos137.Shift.Pair.polarized_stable
