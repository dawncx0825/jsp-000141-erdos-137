import ScalarFrameCarryCapacity
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


namespace Hashing
open scoped BigOperators
variable {X Y U : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype U] [Nonempty U]
def score (x y : Y) : ℝ := (if x = y then (Fintype.card Y : ℝ) else 0) - 1

omit [Nonempty Y] in
theorem score_sum (x : Y) : 𝔼 y, score x y = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [score,Finset.sum_sub_distrib]

theorem orthogonal (x z : Y) : 𝔼 y, score x y * score z y = score x z := by
  simp only [score.eq_def z,mul_sub,mul_one,mul_ite,mul_zero,Finset.expect_sub_distrib,score_sum,sub_zero]
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_ite_eq,ite_eq_left (mem_univ _),
    mul_div_cancel_right₀ _ (by positivity)]


def skip (f : X → Y) (y : Y) : ℝ := if y ∈ Set.range f then 0 else 1

theorem misses (f : X → Y) :
    𝔼 y, skip f y ≤ 𝔼 x, 𝔼 z, score (f x) (f z) := by
  calc
    _ ≤ 𝔼 y : Y, (𝔼 x : X, score (f x) y) ^ 2 := by
      refine Finset.expect_le_expect fun y _ => ?_
      by_cases h : y ∈ Set.range f
      · rw [skip,ite_eq_left h]
        exact _root_.sq_nonneg (𝔼 x : X, score (f x) y)
      have he : ∀ x, f x ≠ y := fun x hx => h ⟨x,hx⟩
      simp [skip,h,score,he]
    _ = _ := by
      simp_rw [pow_two,Finset.expect_mul,Finset.mul_expect]
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [Finset.expect_comm]
      simp only [orthogonal]

theorem select (f : U → X → Y)
    (h : ∀ x z, x ≠ z → 𝔼 u, score (f u x) (f u z) ≤ 0) :
    ∃ u, 𝔼 y, skip (f u) y ≤ (Fintype.card Y : ℝ)/Fintype.card X := by
  have hm : 𝔼 u, 𝔼 y, skip (f u) y ≤ (Fintype.card Y : ℝ)/Fintype.card X := by
    refine (Finset.expect_le_expect fun u _ => misses (f u)).trans ?_
    rw [Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
    rw [Finset.expect_comm,Fintype.expect_eq_sum_div_card]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      _ ≤ ∑ z, (if x = z then (Fintype.card Y : ℝ) else 0) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases he : x = z
        · subst z
          simp [score]
        simpa only [he,ite_false] using h x z he
      _ = _ := by simp
  simpa using Finset.exists_le_of_expect_le Finset.univ_nonempty hm

end Hashing

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
