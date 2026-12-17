import UpChebScalarRows
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up
open NeutralSubstitution (logBand logBand_lo logBand_hi)
open scoped Topology Classical
noncomputable section

variable {E J : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype J] [Nonempty J] {b : ℝ} (m : Mesh b) (φ : J → Gal(E/ℚ))
    (A : J → ↥m.s → ℕ) (h : Distribution E) (hin : Function.Injective φ)

theorem old_width {g : ℝ} (hg : 0 < g) (t : ℝ) :
    g ≤ exp g * exp t * (logBand hg t).width := by
  rw [Band.width,logBand_lo,logBand_hi,mul_sub,mul_one_div_cancel (by positivity)]
  rw [show exp g * exp t * (1 / exp t) = exp g by field_simp]
  linarith only [add_one_le_exp g]

include h hin in
theorem old_short {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : ℝ in 𝓝 0, ∀ hg : 0 < g, ∀ᶠ t : ℝ in atTop,
      (allRate m A E - ε)*g ≤ totalPole m φ A (exp g) (exp t) * (logBand hg t).width := by
  have ht : Tendsto exp (𝓝 0) (𝓝 1) := by simpa using Real.continuous_exp.tendsto 0
  have hc : ∀ᶠ g : ℝ in 𝓝 0, (allRate m A E-ε)*exp g ≤ allRate m A E - ε/2 :=
    (ht.const_mul _).eventually (ge_mem_nhds (by simp; linarith))
  filter_upwards [hc, ht.eventually (total_approx m φ A h hin (half_pos he))] with g hg h'
  intro hpos
  filter_upwards [tendsto_exp_atTop.eventually (h' (one_le_exp_iff.mpr hpos.le))] with t ht'
  have hw := (logBand hpos t).width_pos.le
  rcases le_total (allRate m A E - ε) 0 with hl|hl
  · refine (mul_nonpos_of_nonpos_of_nonneg hl hpos.le).trans (mul_nonneg ?_ hw)
    exact sum_nonneg fun v _ => mul_nonneg v.place.weight_pos.le
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast v.resPrime.prop.one_lt.le)))
  refine (mul_le_mul_of_nonneg_left (old_width hpos t) hl).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hg (exp_pos t).le).trans ht') hw

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.old_short
