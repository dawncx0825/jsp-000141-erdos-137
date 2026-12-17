import ShiftBernSum

namespace Erdos137.Shift
open Real
open scoped ArithmeticFunction
noncomputable section

theorem bernPair_product (x : ℝ) (p : ℕ × ℕ) :
    bernPair x p = Λ p.1 * bernCos x (p.1*p.2) := by
  unfold bernPair bernCos
  rw [Nat.cast_mul,show (p.2:ℝ)*(2*π)*(p.1*x) = p.1*p.2*(2*π)*x by ring]
  simp only [div_eq_mul_inv,mul_pow,mul_inv]
  ring

theorem bernPair_fiber (x : ℝ) (k : ℕ) :
    (∑' p : (fun q : ℕ × ℕ => q.1*q.2) ⁻¹' {k}, bernPair x p.val) =
      log k / (2*π^2*k^2) * (cos (k*(2*π)*x)-1) := by
  have he : (∑' p : (fun q : ℕ × ℕ => q.1*q.2) ⁻¹' {k}, bernPair x p.val) =
      log k * bernCos x k := by
    have h (p : (fun q : ℕ × ℕ => q.1*q.2) ⁻¹' {k}) :
        bernPair x p.val = Λ p.val.1 * bernCos x k := by
      rw [bernPair_product,show p.val.1*p.val.2=k from p.property]
    simp_rw [h]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [bernCos]
    rw [show (fun q : ℕ × ℕ => q.1*q.2) ⁻¹' {k} = k.divisorsAntidiagonal by ext; simp [hk],
      Finset.tsum_subtype' k.divisorsAntidiagonal (fun q => Λ q.1 * bernCos x k),
      Nat.sum_divisorsAntidiagonal (fun d _ => Λ d * bernCos x k),
      ← Finset.sum_mul,ArithmeticFunction.vonMangoldt_sum]
  rw [he,bernCos]
  ring

theorem sum_log_cos (x : ℝ) :
    HasSum (fun k : ℕ => log k / (2*π^2*k^2) * (cos (k*(2*π)*x)-1))
      (∑' p, bernPair x p) := by
  have h := (summable_bernPair x).hasSum.tsum_fiberwise (fun q => q.1*q.2)
  simp_rw [bernPair_fiber] at h
  exact h

theorem summable_log_cos (x : ℝ) :
    Summable (fun k : ℕ => log k / (2*π^2*k^2) * (cos (k*(2*π)*x)-1)) :=
  (sum_log_cos x).summable

theorem primitiveSaw_fourier (x : ℝ) :
    (∑' n : ℕ, Λ n / (n:ℝ)^2 * primitiveSaw (n*x)) =
      ∑' k : ℕ, log k / (2*π^2*k^2) * (cos (k*(2*π)*x)-1) :=
  (sum_mangoldt_saw x).tsum_eq.trans (sum_log_cos x).tsum_eq.symm

end
end Erdos137.Shift
#print axioms Erdos137.Shift.primitiveSaw_fourier
#print axioms Erdos137.Shift.integral_saw
#print axioms Erdos137.Shift.summable_log_cos
#print axioms Erdos137.Shift.summable_mangoldt_saw
