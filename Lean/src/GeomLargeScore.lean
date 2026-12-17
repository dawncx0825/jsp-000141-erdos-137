import GeomActualRun

/- At a fixed radius vector the residual shifts are bounded constants.
   The original quadratic floor pays for all occupied monomials, even
   if individual reserve variables have negative score. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Routing
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators
variable {E X J D : Type} [Field E] [NumberField E] [Fintype J] [Fintype D]
  {A : Env X} {N : ℕ} {P : Mux E A J D N} (R : Routing P)
  (r : ∀ i, R.ι i → ℝ) (κ M C u : ℝ)

omit [NumberField E] [Fintype J] in
theorem large :
    ∀ᶠ T : ℝ in atTop, ∀ i t,
      M ≤ ∑ j ∈ R.path i (R.slot i t), (R.weight T i j + κ*r i j) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro t
  let a := ∑ j ∈ R.path i (R.slot i t), κ*r i j
  have hl := (P.base i).pos
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((M-a)/(P.base i).lo)] with T hT h
  have hs : M - a ≤ T^2 * (P.base i).lo :=
    ((div_le_iff₀ hl).mp h).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [hT]) hl.le)
  have hp : 0 ≤ P.coeffScore 1 T i t.1 :=
    mul_nonneg (div_pos (bandAt _ _).pos (sub_pos.mpr (ratio_lt _))).le
      (mul_nonneg zero_le_one (zero_le_one.trans hT))
  rw [sum_add_distrib,R.exactSum]
  simp only [Mux.score,floorScore,height,one_mul,Pi.zero_apply,ite_self,add_zero,sub_zero]
  unfold a at hs
  linarith only [hs,hp]

theorem safe_ordinary [Fintype X] (hM : 0 ≤ M) :
    ∀ᶠ T : ℝ in atTop, ∀ (b : ℕ) i,
      High (R.weights r κ T C u b) (M/b) (R.subtract b i) ∧
      ∀ x, High (shiftWeight (R.weights r κ T C u b) (M/b)) 0 (R.ordinary T b i x) := by
  filter_upwards [R.large r κ M] with T h b i
  have hh (t : P.Term i) : M / b ≤ ∑ j ∈ R.path i (R.slot i t),
      R.weights r κ T C u b (.inl ⟨i,j⟩) := by
    rw [show (∑ j ∈ R.path i (R.slot i t), R.weights r κ T C u b (.inl ⟨i,j⟩)) =
        ∑ j ∈ R.path i (R.slot i t), (R.weight T i j + κ*r i j)/b from rfl,← sum_div]
    exact div_le_div_of_nonneg_right (h i t) (Nat.cast_nonneg _)
  exact ⟨R.subtract_high b i _ _ hh,fun x => R.ordinary_high _ i x fun t =>
    (div_nonneg hM (Nat.cast_nonneg b)).trans (hh t)⟩

end Erdos137.Relative.Multiplex.Routing
#print axioms Erdos137.Relative.Multiplex.Routing.safe_ordinary
