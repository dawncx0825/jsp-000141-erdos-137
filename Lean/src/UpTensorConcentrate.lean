import UpTensorTail
namespace Erdos137.Calibration
open Real Finset
open scoped Classical BigOperators
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

def mean (h : I → A → ℝ) := ∑ i, 𝔼 j, h i j

def depth (D : ℝ) (h : I → A → ℝ) (x : I → A) := D + ∑ i, h i (x i)

theorem concentration (D : ℝ) (h : I → A → ℝ) {R n : ℝ}
    (hr : 0 < R) (hb : ∀ i j, h i j ∈ Set.Icc 0 R) (hn : 1 ≤ n)
    (hs : (Fintype.card I:ℝ) ≤ n^4) :
    (𝔼 x : I → A, outside (2*R*n^3) (depth D h x - (D+mean h))) ≤
      2 * exp (-(n^2)) := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hp : 0 < R*n := by positivity
  let f := fun i j => (h i j - 𝔼 a, h i a) / (R*n)
  have hz (i) : (𝔼 j, f i j) = 0 := by
    simp only [f,div_eq_mul_inv,← expect_mul,expect_sub_distrib,expect_const univ_nonempty,
      sub_self,zero_mul]
  have hh (i j) : |f i j| ≤ 1/n := by
    have ha : (𝔼 k, h i k) ∈ Set.Icc 0 R :=
      ⟨expect_nonneg fun k _ => (hb i k).1,expect_le univ_nonempty fun k _ => (hb i k).2⟩
    unfold f
    rw [abs_div,abs_of_pos hp,div_le_div_iff₀ hp hn']
    have hu : |h i j - 𝔼 k, h i k| ≤ R := abs_le.mpr
      ⟨by linarith [(hb i j).1,ha.2],by linarith [(hb i j).2,ha.1]⟩
    simpa using mul_le_mul_of_nonneg_right hu hn'.le
  have ht := exponential_tail f hz hh ((div_le_one hn').mpr hn) (2*n^2)
  have he (x : I → A) : outside (2*R*n^3) (depth D h x - (D+mean h)) =
      outside (2*n^2) (∑ i, f i (x i)) := by
    have ht' : (∑ i, f i (x i)) = (depth D h x - (D+mean h)) / (R*n) := by
      simp [f,depth,mean,← sum_div,sum_sub_distrib]
    rw [ht']
    simp only [outside,abs_div,abs_of_pos hp,le_div_iff₀ hp,
      show 2*n^2*(R*n) = 2*R*n^3 by ring]
  simp_rw [he]
  refine ht.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) zero_le_two)
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (1/n)),
    show n^4 * (1/n)^2 = n^2 by field_simp]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.concentration
