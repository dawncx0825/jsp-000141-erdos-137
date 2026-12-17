import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Analysis.SpecificLimits.Basic

namespace Erdos137.Relative
open NumberField NumberField.mixedEmbedding Filter Topology Finset
open scoped Classical
noncomputable section

def roundCoeff (x : ℝ) (k : ℕ) : ℤ :=
  (⌊x*k⌋₊:ℤ) - (⌊(-x)*k⌋₊:ℤ)

theorem round_coeff (x : ℝ) :
    Tendsto (fun k : ℕ => (k:ℝ)⁻¹ * (roundCoeff x k:ℝ)) atTop (𝓝 x) := by
  have h {a : ℝ} (ha : 0 ≤ a) :=
    (tendsto_nat_floor_mul_div_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  rcases le_total 0 x with hx|hx
  · apply (h hx).congr'
    filter_upwards with k
    have hz : ⌊(-x)*k⌋₊ = 0 :=
      Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (Nat.cast_nonneg _))
    rw [roundCoeff,hz]
    simp [div_eq_inv_mul]
  · have ht := (h (neg_nonneg.mpr hx)).neg
    rw [neg_neg] at ht
    apply ht.congr'
    filter_upwards with k
    have hz : ⌊x*k⌋₊ = 0 := Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg _))
    rw [roundCoeff,hz]
    simp [div_eq_inv_mul]

variable {E : Type} [Field E] [NumberField E]

/-- Simultaneous approximation in the integer lattice, with dilation k.
This normalization is shared with the packet-row multipliers. -/
theorem round_mixed (x : mixedSpace E) :
    ∃ a : ℕ → 𝓞 E, Tendsto (fun k : ℕ => (k:ℝ)⁻¹ • mixedEmbedding E (a k)) atTop (𝓝 x) := by
  let B := latticeBasis E
  let y (k : ℕ) := ∑ i, roundCoeff (B.repr x i) k • B i
  have hy (k : ℕ) : y k ∈ mixedEmbedding.integerLattice E := by
    rw [← mem_span_latticeBasis]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  choose a ha using hy
  refine ⟨a,?_⟩
  have he (k : ℕ) : mixedEmbedding E (a k) = y k := ha k
  simp_rw [he,y,Finset.smul_sum,← Int.cast_smul_eq_zsmul ℝ,smul_smul]
  have ht := tendsto_finsetSum univ (fun i _ => (round_coeff (B.repr x i)).smul_const (B i))
  rw [B.sum_repr] at ht
  exact ht

theorem round_infinite [IsTotallyComplex E] (x : InfinitePlace E → ℂ) :
    ∃ a : ℕ → 𝓞 E, ∀ v : InfinitePlace E,
      Tendsto (fun k : ℕ => v.embedding (a k)/(k:ℂ)) atTop (𝓝 (x v)) := by
  obtain ⟨a,ha⟩ := round_mixed (E:=E) (0,fun v => x v.val)
  refine ⟨a,fun v => ?_⟩
  let w : {v : InfinitePlace E // v.IsComplex} := ⟨v,IsTotallyComplex.isComplex v⟩
  have ht := ((continuous_apply w).comp continuous_snd).continuousAt.tendsto.comp ha
  simpa only [Function.comp_def,Prod.smul_snd,Pi.smul_apply,mixedEmbedding_apply_isComplex,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_inv_mul,w] using ht

end
end Erdos137.Relative
#print axioms Erdos137.Relative.round_infinite
