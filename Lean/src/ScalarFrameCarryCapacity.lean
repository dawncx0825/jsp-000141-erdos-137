import ScalarFrameCarryWidths
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}
namespace Context
variable (c : Context K I) (hp : 0 < n) (D : I → ℕ)


variable {H p d : ℕ}

theorem prod_width (hd : d ≤ n) :
    ∏ j, width n H p d j = H^n * p^d := by
  have h : ∏ j : Fin n, (if j.val < d then p else 1) = p^d := by
    have hi : ∑ j : Fin n, (if j.val < d then 1 else 0 : ℕ) = d := by
      simpa [Local.count] using Local.count_sum 0 d hd
    conv_rhs => rw [← hi, ← Finset.prod_pow_eq_pow_sum]
    exact prod_congr rfl fun j _ => by split <;> simp
  simp only [width,prod_mul_distrib,h,prod_const,card_univ,Fintype.card_fin]

include hp in
theorem capacity_width (hd : d ≤ n) (h : c.Moduli D (width n H p d)) :
    c.logSize D = Module.finrank ℚ K * (n * log H + d * log p) := by
  have hc : Nat.card (c.Global hp D) = (H^n * p^d)^Module.finrank ℚ K := by
    rw [c.size_of_moduli hp D h,Finset.prod_pow,prod_width hd]
  have good : (H:ℝ)^n * (p:ℝ)^d ≠ 0 := by
    have hq := c.positive hp D
    rw [hc] at hq
    have : 0 < H^n * p^d := Nat.pos_of_ne_zero fun e => by
      rw [e,zero_pow (Module.finrank_pos (R:=ℚ) (M:=K)).ne'] at hq
      exact lt_irrefl _ hq
    exact_mod_cast this.ne'
  have hh := c.capacity hp D
  rw [hc,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.log_pow,
    Real.log_mul (left_ne_zero_of_mul good) (right_ne_zero_of_mul good),
    Real.log_pow,Real.log_pow] at hh
  exact hh.symm

end Context

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
