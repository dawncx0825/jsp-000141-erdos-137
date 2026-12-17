import UpPersistence

namespace Erdos137.Up
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Finset Gauge OAI.NumberTheory.Beal
open NeutralSubstitution (rowHeight rowHeight_nonneg Row)
open scoped Classical Topology
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

/-- A fixed finite list of coefficient forms controls arbitrarily many places.
The form used at a place may depend on the row. -/
theorem form_control (f : I → Row K →ₗ[K] K) :
    ∃ C : ℝ, ∀ (x : Row K) (r : Place K → ℝ) {m : ℝ}, HasMean r m →
      (∀ v : Place K, log (Gauge.sup v x) ≤ r v ∨
        ∃ i, f i x ≠ 0 ∧ log (v.abv (f i x)) ≤ r v) →
      -m ≤ Fintype.card I * rowHeight x + C := by
  choose E hE h using fun i => good_sup.lower (P:=Place K) (f i)
  obtain ⟨B,hB,hpos,hBE⟩ := exists_light_bound hE
  refine ⟨Fintype.card I * mean B,?_⟩
  intro x r m hm hr
  let s := univ.filter fun i => f i x ≠ 0
  let g := fun i (v : Place K) => log (Gauge.sup v x) + B v - log (v.abv (f i x))
  have hg (i : I) : HasMean (g i) (rowHeight x + mean B - 0) :=
    ((good_sup.hasMean_height x).add hB.hasMean).sub (hasMean_log _)
  have hnn (v : Place K) (i : I) (hi : i ∈ s) : 0 ≤ g i v := by
    have hfx := (mem_filter.mp hi).2
    exact sub_nonneg.mpr (log_le_of_le_exp_mul (v.abv.pos hfx)
      ((h i v x).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hBE v i))
        (good_sup.nonneg ..))))
  have hs := hasMean_sum (s:=s) (f:=g) (m:=fun _ => rowHeight x + mean B - 0) (fun i _ => hg i)
  have he : rowHeight x ≤ m + ∑ _i ∈ s, (rowHeight x + mean B - 0) := by
    refine (good_sup.hasMean_height x).le (hm.add hs) ?_
    intro v
    rcases hr v with hv|⟨i,hi,hle⟩
    · exact hv.trans (le_add_of_nonneg_right (sum_nonneg (hnn v)))
    · have hh := single_le_sum (f:=fun i => g i v) (hnn v)
        (show i ∈ s from mem_filter.mpr ⟨mem_univ _,hi⟩)
      unfold g at hh ⊢
      linarith [hpos v]
  rw [sum_const,nsmul_eq_mul,sub_zero] at he
  have hz : 0 ≤ mean B := hasMean_zero.le hB.hasMean hpos
  have hc : (s.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ s
  have hx := rowHeight_nonneg x
  linarith [mul_le_mul_of_nonneg_right hc (add_nonneg hx hz)]

end
end Erdos137.Up
#print axioms Erdos137.Up.form_control
