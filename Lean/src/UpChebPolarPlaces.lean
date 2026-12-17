import UpChebRealSplit
import UpOrthoUniform

namespace Erdos137.PrimeSplit
open NumberField Filter Finset OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Real
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem many_polar_split (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (N : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (I : Type) [Fintype I], (Fintype.card I:ℝ) ≤ x^3 →
      ∃ v : I → FinPlace K, Function.Injective (fun i => (v i).resPrime.val) ∧
      ∀ i, (v i).abv (discr K) = 1 ∧ (v i).e = 1 ∧ (v i).f = 1 ∧ N < (v i).resPrime.val ∧
        ((v i).resPrime.val:ℝ) ∈ Set.Icc (exp (x^3)) (exp (2*x^3)) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (fixed_log_window K N zero_lt_one)
  filter_upwards [(tendsto_pow_atTop (α:=ℝ) (by decide : 3 ≠ 0)).eventually
    (eventually_ge_atTop b)] with x hx
  intro I hI hcard
  let e := Fintype.equivFin I
  choose v ha he hf hn hl hu using fun i : I =>
    hb (x^3+(e i).val) ((show b ≤ x^3 from hx).trans (le_add_of_nonneg_right (by positivity)))
  have h (i j : I) (hij : e i < e j) :
      log (v i).resPrime.val < log (v j).resPrime.val := by
    have ht : ((e i).val:ℝ)+1 ≤ (e j).val := by exact_mod_cast hij
    linarith only [hu i,hl j,ht]
  refine ⟨v,fun i j heq => e.injective ?_,fun i => ⟨ha i,he i,hf i,hn i,?_⟩⟩
  · change (v i).resPrime.val = (v j).resPrime.val at heq
    rcases lt_trichotomy (e i) (e j) with hij|hij|hij
    · exact ((h i j hij).ne (by rw [heq])).elim
    · exact hij
    exact ((h j i hij).ne (by rw [heq])).elim
  have hp : (0:ℝ) < (v i).resPrime.val := by exact_mod_cast (v i).resPrime.property.pos
  constructor
  · exact (Real.le_log_iff_exp_le hp).mp ((le_add_of_nonneg_right
      (Nat.cast_nonneg (e i).val)).trans (hl i).le)
  apply (Real.log_le_iff_le_exp hp).mp
  have hj : ((e i).val:ℝ)+1 ≤ Fintype.card I := by exact_mod_cast (e i).isLt
  linarith only [hu i,hj,hcard]

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.many_polar_split

