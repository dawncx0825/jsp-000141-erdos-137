import GeomNeutral

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Scalar Finset
open scoped Classical BigOperators
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
  (n : ℕ) (e : ℝ) (T : Profile) (p : I → Profile) (f : J → Profile)
  (s : GraphScale I J)

def blockSlope (b : ℝ) : Option J → ℝ
  | none => ((n:ℝ)+1)*e*b + e*s.G - e*(n+1)*n*T.B
  | some j => e*b + e*s.scalarG j - (f j).B

def discountDepth : Option J → ℝ
  | none => n*T.R
  | some j => (f j).R/e

def predict (b : ℝ) (t : Option J → ℝ) :=
  ∑ i, t i*blockSlope n e T f s b i

def reduced (t : Option J → ℝ) := fun i => t i - discountDepth n e T f i

theorem cold_difference (he : 0 < e)
    (hr : (∑ i, (p i).R) = e*(n+1)*n*T.R + ∑ j, (f j).R)
    (b : ℝ) (t : Option J → ℝ) :
    predict n e T f s b (reduced n e T f t) - predict n e T f s b t =
      -b*(∑ i, (p i).R) + graphBlocks n e T f s := by
  rw [predict,predict,← sum_sub_distrib,Fintype.sum_option,hr,graphBlocks]
  rw [mul_add,mul_sum,add_add_add_comm,← sum_add_distrib]
  apply congrArg₂ (· + ·)
  · simp only [reduced,discountDepth,blockSlope]
    ring
  refine sum_congr rfl fun j _ => ?_
  simp only [reduced,discountDepth,blockSlope]
  field_simp
  ring

theorem cold_average {A : Type} [Fintype A] [Nonempty A] (he : 0 < e)
    (hr : (∑ i, (p i).R) = e*(n+1)*n*T.R + ∑ j, (f j).R)
    (W : ℝ) (L : A → ℝ) (t : Option J → ℝ) :
    (𝔼 a, (predict n e T f s (W-L a) (reduced n e T f t) - predict n e T f s (W-L a) t)) =
      -(W-(𝔼 a, L a))*(∑ i, (p i).R) + graphBlocks n e T f s := by
  simp_rw [cold_difference n e T p f s he hr]
  rw [expect_add_distrib,expect_const univ_nonempty,← expect_mul,expect_neg_distrib,
    expect_sub_distrib,expect_const univ_nonempty]

end
end Erdos137.Up
#print axioms Erdos137.Up.cold_average
