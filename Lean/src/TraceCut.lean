import TraceRank

namespace Erdos137.Trace
open Real MeasureTheory Set FourierTransform Filter Topology
open scoped ComplexConjugate
noncomputable section

def cut (X : ℕ) : ℝ → ℂ := (Iic (X:ℝ)).indicator traceF

def multiplier (t : ℝ) := (kernel (vertical t) + kernel (1-vertical t))/2

def spectralCut (X : ℕ) (t : ℝ) :=
  multiplier t * 𝓕 (line (cut X)) t * conj (𝓕 (line (cut X)) t)

def contact (X : ℕ) (u : ℝ) := (carry u:ℝ) *
  (∑ i ∈ Finset.range (X+1), ArithmeticFunction.vonMangoldt i * (carry (u/i):ℝ))/u^2

theorem contact_integral {X : ℕ} (hX : 9 ≤ X) :
    (∫ u in (1:ℝ)..X, contact X u) = (∫ u in (1:ℝ)..X, density u) +
      log 9 * (∫ u in (1:ℝ)..X, (carry u:ℝ)/u) := by
  have hx : (9:ℝ) ≤ X := by exact_mod_cast hX
  have hp : (0:ℝ) < X := by linarith
  have hd : IntervalIntegrable density volume 1 X :=
    (density_integrable.mono_set (posOn one_pos hp)).intervalIntegrable
  have hb : IntervalIntegrable (fun u => (carry u:ℝ)/u) volume 1 X := by
    simp only [div_eq_mul_inv]
    exact (carryInt one_pos hp).mul_continuousOn (continuousOn_id.inv₀
      (fun x hx => (show 0 < x from posOn one_pos hp hx).ne'))
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add hd (hb.const_mul _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith)]
  intro u hu
  have hf : ⌊u⌋₊ ≤ X := (Nat.floor_mono hu.2).trans (Nat.floor_natCast _).le
  have hu' := zero_lt_one.trans_le hu.1
  simp only [contact,primeConvolution X u hf,density,centered]
  field_simp
  ring

theorem energy_bound {X : ℕ} (hX : 9 ≤ X) :
    (∫ t : ℝ, spectralCut X t).re +
      (∫ u in (1:ℝ)..X, (carry u:ℝ)/u) * (∫ u in (1:ℝ)..X, (carry u:ℝ)/u^2) -
      (∫ u in (1:ℝ)..X, contact X u) ≤
    (∫ t : ℝ, spectralCut X t).re - (∫ u in (1:ℝ)..X, density u) := by
  have hx : (9:ℝ) ≤ X := by exact_mod_cast hX
  have hb : 0 ≤ ∫ u in (1:ℝ)..X, (carry u:ℝ)/u := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro u hu
    exact div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hu.1)
  rw [contact_integral hX]
  linarith only [mul_le_mul_of_nonneg_left (rank_bound hx) hb]

theorem cut_line (X : ℕ) :
    line (cut X) = {x : ℝ | exp (-x) ≤ X}.indicator (line traceF) := by
  ext x
  simp only [line,cut,Set.indicator,mem_Iic,mem_setOf_eq]
  split <;> simp

lemma cut_l1 (X : ℕ) : Integrable (line (cut X)) := by
  rw [cut_line]
  exact traceF_l1.indicator (measurableSet_le (by fun_prop) measurable_const)

lemma cut_l2 (X : ℕ) : MemLp (line (cut X)) 2 := by
  rw [cut_line]
  exact traceF_l2.indicator (measurableSet_le (by fun_prop) measurable_const)
end
end Erdos137.Trace
#print axioms Erdos137.Trace.energy_bound
#print axioms Erdos137.Trace.cut_l2
