import GeomHermiteArray

/- The actual marked array. Only the quadratic average and the common
   holomorphic multiplier remain to be estimated on the torus. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open scoped BigOperators
open Gauss Cone Finset Newton Real
variable {A X I : Type} [Field A] [CharZero A] [Fintype I] [Fintype X] [Nonempty X]
  {ι : I → Type} [∀ i, Fintype (ι i)] {R : Wired A X ι}

def overhead (I X : Type) [Fintype I] := (Fintype.card I : ℝ) * (1 + log (Nat.card X))

theorem overhead_nonneg : 0 ≤ overhead I X :=
  mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg zero_le_one (log_nonneg (by exact_mod_cast (Nat.card_pos (α := X)))))

namespace Model
variable (M : Model R) (σ : Poly A X ι →+* ℂ) (C : ℝ)

def Regular := Strict (scaled C (fun i j => σ (M.Z i j)))

def energy (h : M.Regular σ C) (x : X) := Q _ h (linear C (fun i => σ (M.y x i))) / 2

omit [Fintype X] [Nonempty X] [CharZero A] in
theorem energy_nonneg (h : M.Regular σ C) (x : X) : 0 ≤ M.energy σ C h x :=
  div_nonneg (Q_nonneg _ h _) (by norm_num)

theorem array_norm (h : M.Regular σ C) (b : ℕ) (hb : 0 < b)
    (hm : ∀ i (k : Fin (Nat.card X)), ‖σ (marker i k)‖ ≤ exp (-b * pen (exp (-2*C)) b k.val))
    {L : ℝ} (hl : ‖σ M.φ‖ ≤ exp L) (x : X) (k : I → Fin (Nat.card X)) :
    ‖σ (M.array b x k)‖ ≤ exp (b * (M.energy σ C h x + L) + overhead I X) := by
  have he : σ (scalar b) = (2 * (b : ℂ))⁻¹ := by
    simp only [scalar, RingHom.map_rat_algebraMap]
    simp
  have hd (i) : (degree k i : ℝ) ≤ Nat.card X := by exact_mod_cast (k i).isLt.le
  have hn : (1 : ℝ) ≤ Nat.card X := by exact_mod_cast Nat.card_pos (α := X)
  have h₁ := eval_bound σ (scalar b) (M.y x) M.Z M.symm C b (by exact_mod_cast hb)
    he h (degree k) hn hd
  have h₂ : (∏ i, ‖σ (marker i (k i))‖) ≤ exp (-b * charge C b (degree k)) := by
    rw [charge, mul_sum, exp_sum]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hm i (k i)
  rw [array, map_mul, map_mul, map_prod, map_pow, norm_mul, norm_mul, norm_prod, norm_pow,
    mul_right_comm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hl b) (by positivity) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_
  rw [← exp_nat_mul, ← exp_add, overhead, energy]
  congr 1
  ring

theorem arch (h : M.Regular σ C) (b : ℕ) (hb : 0 < b)
    (hm : ∀ i (k : Fin (Nat.card X)), ‖σ (marker i k)‖ ≤ exp (-b * pen (exp (-2*C)) b k.val))
    {L Z B : ℝ} (hl : ‖σ M.φ‖ ≤ exp L) (hz : 0 ≤ L + Z)
    (he : (𝔼 x, M.energy σ C h x) + L ≤ B) :
    ∃ g : X → ℝ, (∀ x, 0 ≤ g x + b * Z) ∧
      (∀ x k, ‖σ ((M.coupled b).gears.coeff x k)‖ ≤ exp (g x)) ∧
      (𝔼 x, g x) ≤ b * B + overhead I X := by
  refine ⟨fun x => b * (M.energy σ C h x + L) + overhead I X, ?_,
    M.array_norm σ C h b hb hm hl, ?_⟩
  · intro x
    have hn := add_nonneg (mul_nonneg (Nat.cast_nonneg b)
      (add_nonneg (M.energy_nonneg σ C h x) hz)) (overhead_nonneg (I := I) (X := X))
    linarith only [hn]
  · rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect,
      expect_add_distrib, expect_const univ_nonempty]
    exact add_le_add (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg b)) le_rfl

end Model
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Model.arch
