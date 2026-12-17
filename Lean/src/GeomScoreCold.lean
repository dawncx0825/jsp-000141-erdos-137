import GeomScoreWarp
import GeomHermiteCold

/- Turn the power support estimates into actual Gauss valuations.
   No generic noncancellation assumption on polynomials is used. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset MvPolynomial
open scoped Classical
variable {α A K : Type} [Field A] [Field K] [NumberField K]
    {j : K →+* A} {w : α → ℝ} {s : ℝ} {P : MvPolynomial α A}

theorem ultra_sum {B : Type} [Field B] {p : PriceAt B} (d : Finset α) (f : α → B)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ d, p.av (f i) ≤ r) : p.av (∑ i ∈ d, f i) ≤ r := by
  induction d using Finset.induction_on with
  | empty => simpa
  | @insert a d ha ih =>
    rw [sum_insert ha]
    exact (p.ultra ..).trans (max_le (h _ (mem_insert_self ..))
      (ih (fun i hi => h i (mem_insert_of_mem hi))))

theorem High.av [Finite α] (h : High w s P) (S : Gauss.System j) :
    S.cold.av (S.arena.eval w P) ≤ Real.exp (-s) := by
  rw [Arena.eval,expand (P := P) (D := P.support) Subset.rfl]
  refine ultra_sum _ _ (Real.exp_pos _).le fun d _ => ?_
  rw [map_mul,mon_radius (w := -w) (S.generic_cold.av_x w),map_neg,S.cold_emb]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (trivAV_le_one _)).trans
    (Real.exp_le_exp.mpr (neg_le_neg (h d.val d.property)))

theorem High.cold [Finite α] (h : High w s P) (S : Gauss.System j) (hs : 0 ≤ s) :
    S.arena.eval w P ∈ S.cold.int := by
  rw [PriceAt.mem_int]
  exact (h.av S).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))

theorem High.ratio [Finite α] (h : High w s P) (S : Gauss.System j) (i : α)
    (hi : w i ≤ s) : S.arena.eval w P / S.arena.x w i ∈ S.cold.int := by
  rw [PriceAt.mem_int,map_div₀,S.generic_cold.av_x,div_le_iff₀ (Real.exp_pos _),one_mul]
  exact (h.av S).trans (Real.exp_le_exp.mpr (neg_le_neg hi))

end Erdos137.Relative
#print axioms Erdos137.Relative.High.av
#print axioms Erdos137.Relative.High.ratio
