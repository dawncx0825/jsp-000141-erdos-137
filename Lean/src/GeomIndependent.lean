import GeomCalibrated

/- Exact orthogonality of independent assignment coordinates.
   The finite alphabets need not have zero mean. -/
noncomputable section
namespace Erdos137.Relative.Joint.Noise
open Finset
open scoped Classical BigOperators RealInnerProductSpace NNRat

variable {I X J : Type} [Fintype J] [Fintype X] [Nonempty X]

theorem translated (f : X → ℂ) (z : ℂ) (hf : (𝔼 x, f x) = 0) :
    (𝔼 x, ‖f x + z‖^2) = (𝔼 x, ‖f x‖^2) + ‖z‖^2 := by
  have h : (𝔼 x, inner ℝ (f x) z) = 0 := by
    change (𝔼 x, (((innerₗ ℂ).flip z).restrictScalars ℚ≥0) (f x)) = _
    rw [← map_expect,hf,map_zero]
  simp only [norm_add_sq_real,expect_add_distrib,← mul_expect,Fintype.expect_const,h,
    mul_zero,add_zero]

theorem sq_center (f : X → ℂ) :
    (𝔼 x, ‖center f x‖^2) ≤ 𝔼 x, ‖f x‖^2 := by
  have h := translated (center f) (𝔼 x, f x) (centered f)
  simp only [center,sub_add_cancel] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq h.symm

theorem scaled_center (f : X → ℂ) (a : ℂ) :
    (𝔼 x, a * center f x) = 0 := by
  rw [← mul_expect,centered,mul_zero]

theorem independent (s : Finset I) (ι : I ↪ J) (f : I → X → ℂ)
    (hf : ∀ i, (𝔼 x, f i x) = 0) (a : ℂ) :
    (𝔼 x : J → X, ‖(∑ i ∈ s, f i (x (ι i))) + a‖^2) =
      (∑ i ∈ s, 𝔼 x, ‖f i x‖^2) + ‖a‖^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [replace (ι i),sum_insert hi,add_assoc,← ih]
    rw [← Fintype.expect_const (ι := J → X) (𝔼 x, ‖f i x‖^2),← expect_add_distrib]
    refine expect_congr rfl fun x _ => ?_
    have he (b : X) : (∑ j ∈ s, f j (Function.update x (ι i) b (ι j))) =
        ∑ j ∈ s, f j (x (ι j)) := by
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ι.injective.ne (ne_of_mem_of_not_mem hj hi))]
    simp only [sum_insert hi,Function.update_self,he,add_assoc]
    exact translated (f i) _ (hf i)

theorem centered_sum (s : Finset I) (ι : I ↪ J) (f : I → X → ℂ)
    (z : I → ℂ) (a : ℂ) :
    (𝔼 x : J → X, ‖(∑ i ∈ s, z i * center (f i) (x (ι i))) + a‖^2) ≤
      (∑ i ∈ s, ‖z i‖^2 * (𝔼 x, ‖f i x‖^2)) + ‖a‖^2 := by
  rw [independent s ι (fun i x => z i * center (f i) x)
    (fun i => scaled_center _ _) a]
  refine add_le_add (sum_le_sum fun i _ => ?_) le_rfl
  simp only [norm_mul,mul_pow,← mul_expect]
  exact mul_le_mul_of_nonneg_left (sq_center _) (sq_nonneg _)

end Erdos137.Relative.Joint.Noise
#print axioms Erdos137.Relative.Joint.Noise.centered_sum
