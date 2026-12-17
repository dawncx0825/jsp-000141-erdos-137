import UpTensorConcentrate
namespace Erdos137.Calibration.Varying
open Real Finset
open scoped Classical BigOperators
noncomputable section
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Tensor concentration for C5. No probability-space or measurability hypotheses. -/
theorem average_product (f : ∀ i, A i → ℝ) :
    (𝔼 x : (∀ i, A i), ∏ i, f i (x i)) = ∏ i, (𝔼 j, f i j) := by
  simp only [expect_eq_sum_div_card,prod_div_distrib,card_univ,Fintype.card_pi,Nat.cast_prod,Fintype.prod_sum]

theorem product_moment (x : ∀ i, A i → ℝ) (hz : ∀ i, (𝔼 j, x i j) = 0)
    {u : ℝ} (h : ∀ i j, |x i j| ≤ u) (hu : u ≤ 1) :
    (𝔼 y : (∀ i, A i), exp (∑ i, x i (y i))) ≤ exp (Fintype.card I * u^2) := by
  simp_rw [exp_sum]
  rw [average_product (fun i j => exp (x i j)),exp_nat_mul]
  exact (prod_le_prod₀ (fun i _ => expect_nonneg fun j _ => (exp_pos _).le)
    (fun i _ => single_moment _ (hz i) (h i) hu)).trans_eq (by rw [prod_const,card_univ])

theorem exponential_tail (x : ∀ i, A i → ℝ) (hz : ∀ i, (𝔼 j, x i j) = 0)
    {u : ℝ} (h : ∀ i j, |x i j| ≤ u) (hu : u ≤ 1) (b : ℝ) :
    (𝔼 y : (∀ i, A i), outside b (∑ i, x i (y i))) ≤
      2 * exp (Fintype.card I*u^2-b) := by
  have h₁ := product_moment x hz h hu
  have h₂ := product_moment (fun i j => - x i j)
    (by simp [expect_neg_distrib,hz]) (u:=u) (fun i j => by simpa using h i j) hu
  simp only [sum_neg_distrib] at h₂
  refine le_trans (expect_le_expect (fun y _ => outside_le b (∑ i, x i (y i)))) ?_
  rw [← mul_expect,expect_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (exp_pos _).le).trans_eq
  rw [sub_eq_add_neg,exp_add]; ring

def mean (h : ∀ i, A i → ℝ) := ∑ i, 𝔼 j, h i j

def depth (D : ℝ) (h : ∀ i, A i → ℝ) (x : (∀ i, A i)) := D + ∑ i, h i (x i)

theorem concentration (D : ℝ) (h : ∀ i, A i → ℝ) {R n : ℝ}
    (hr : 0 < R) (hb : ∀ i j, h i j ∈ Set.Icc 0 R) (hn : 1 ≤ n)
    (hs : (Fintype.card I:ℝ) ≤ n^4) :
    (𝔼 x : (∀ i, A i), outside (2*R*n^3) (depth D h x - (D+mean h))) ≤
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
  have he (x : (∀ i, A i)) : outside (2*R*n^3) (depth D h x - (D+mean h)) =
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
end Erdos137.Calibration.Varying
#print axioms Erdos137.Calibration.Varying.concentration

