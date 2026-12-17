import ScalarFrameMoment

namespace Erdos137.Scalar.Frame.Cold
open Finset NumberField
open scoped Classical BigOperators ComplexConjugate
noncomputable section
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
  {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]

theorem adjusted_add (hk : 0 < k) (σ : K →+* ℂ) (b z : 𝓞 K) (a : ℂ) :
    adjusted k σ (b + k • z) a = (σ b - a) / k + σ z := by
  have he : ((b + k • z : 𝓞 K):K) = b + k • (z:K) := by simp
  rw [adjusted,he,map_add,map_nsmul,nsmul_eq_mul,add_sub_right_comm,add_div,mul_comm (k:ℂ),
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hk.ne')]

theorem adjusted_bound (hk : 0 < k) (σ : K →+* ℂ)
    (b : X → 𝓞 K) (a : X → ℂ) (z : Z → 𝓞 K) {S t : ℝ}
    (hm : (𝔼 x, ‖σ (b x) - a x‖ ^ 2) ≤ S ^ 2)
    (hz : ∀ y, ‖σ (z y)‖ ≤ S / k) (ht : 2 * (S / k) ≤ Real.exp t) :
    (𝔼 x : X × Z, ‖adjusted k σ (b x.1 + k • z x.2) (a x.1)‖ ^ 2) ≤ Real.exp t ^ 2 := by
  have h (x : X) (y : Z) :
      ‖adjusted k σ (b x + k • z y) (a x)‖ ^ 2 ≤
        2 * (‖σ (b x)-a x‖ ^ 2 / (k:ℝ) ^ 2) + 2 * (S/k) ^ 2 := by
    rw [adjusted_add hk]
    refine (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le _ _).trans (add_le_add le_rfl (hz y))) 2).trans ?_
    rw [norm_div,Complex.norm_natCast,← div_pow]
    nlinarith [_root_.sq_nonneg (‖σ (b x) - a x‖ / (k:ℝ) - S / (k:ℝ))]
  have hpos : 0 ≤ S / k := (norm_nonneg _).trans (hz (Classical.arbitrary Z))
  rw [← univ_product_univ,expect_product]
  refine (expect_le_expect fun x _ => expect_le univ_nonempty fun y _ => h x y).trans ?_
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect,← expect_div]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht 2)
  grw [hm]
  rw [← div_pow]
  ring_nf
  exact le_rfl

end
end Erdos137.Scalar.Frame.Cold
