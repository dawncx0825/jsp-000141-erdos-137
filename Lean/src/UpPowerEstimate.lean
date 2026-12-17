import ScalarDet
import UpLattice

namespace Erdos137.PrimeSplit
open Erdos137.Scalar NumberField Real Polynomial Matrix
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {E : Type} [Field E] (v : AbsoluteValue E ℝ) (R S d : ℝ)

def sumCost : Prop :=
  ∀ x y : E, ∀ t : ℝ, v x ≤ exp (t-d) → v y ≤ exp (t-d) → v (x+y) ≤ exp t

def limits (n : ℕ) (P : E[X]) : Prop :=
  ∀ l : ℕ, v (P.coeff l) ≤ exp (l*R + ((n:ℝ)-l)*S)

theorem limits_one : limits v R S 0 1 := by
  intro l
  by_cases h : l = 0
  · simp [h]
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_one]; omega),map_zero]
  exact (exp_pos _).le

variable (hc : sumCost v d)

include hc in
theorem limits_step {a b : E} (ha : v a ≤ exp (R-d)) (hb : v b ≤ exp (S-d))
    {n : ℕ} {P : E[X]} (hp : limits v R S n P) :
    limits v R S (n+1) ((C a*X+C b)*P) := by
  intro l
  rw [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,Nat.cast_add,Nat.cast_one]
  apply hc
  · cases l with
    | zero =>
      rw [coeff_X_mul_zero,mul_zero,map_zero]
      exact (exp_pos _).le
    | succ l =>
      rw [coeff_X_mul,map_mul]
      refine (mul_le_mul ha (hp l) (v.nonneg _) (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp,Nat.cast_succ]
      linarith
  · rw [map_mul]
    refine (mul_le_mul hb (hp l) (v.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith

include hc in
theorem limits_pow {a b : E} (ha : v a ≤ exp (R-d)) (hb : v b ≤ exp (S-d))
    {n : ℕ} {P : E[X]} (hp : limits v R S n P) (k : ℕ) :
    limits v R S (n+k) ((C a*X+C b)^k*P) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact limits_step v R S d hc ha hb ih

include hc in
theorem rho_limits (n : ℕ) (P : Matrix (Fin 2) (Fin 2) E)
    (ha : ∀ i, v (P i 0) ≤ exp (R-d)) (hb : ∀ i, v (P i 1) ≤ exp (S-d))
    (i j : Fin (n+1)) :
    v (rho n P i j) ≤ exp (j.val*R + ((n:ℝ)-j.val)*S) := by
  have h := limits_pow v R S d hc (ha 0) (hb 0)
    (limits_pow v R S d hc (ha 1) (hb 1) (limits_one v R S) (n-i.val)) i.val
  rw [Nat.zero_add,Nat.sub_add_cancel (by omega : i.val ≤ n),mul_one] at h
  exact h j.val

theorem sumCost_fin {E : Type} [Field E] [NumberField E] (w : FinPlace E) :
    sumCost w.abv 0 := by
  intro x y t hx hy
  rw [sub_zero] at hx hy
  exact (w.isNonarchimedean _ _).trans (max_le hx hy)

theorem sumCost_inf : sumCost v (log 2) := by
  intro x y t hx hy
  apply (map_add_le_add v x y).trans
  rw [exp_sub,exp_log (by norm_num : (0:ℝ) < 2)] at hx hy
  linarith

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.rho_limits
#print axioms Erdos137.PrimeSplit.sumCost_inf
