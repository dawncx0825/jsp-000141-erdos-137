import UpPowerEstimate
namespace Erdos137.PrimeSplit
open Erdos137.Scalar NumberField Real Matrix Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open NeutralSubstitution (Row Box)
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] (n : ℕ)
    (X : Matrix (Fin 2) (Fin 2) E) (z : E)

def liftRows := z • rho n X

theorem lift_independent (B : Module.Basis (Fin 2) E (Row E)) (hz : z ≠ 0) :
    (liftRows n (Matrix.of B) z).det ≠ 0 := by
  have h : IsUnit (Matrix.of B) := Matrix.linearIndependent_rows_iff_isUnit.mp B.linearIndependent
  have hh := (Matrix.isUnit_iff_isUnit_det _).mp h
  rw [liftRows,Matrix.det_smul,rho_det]
  exact mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ hh.ne_zero)

theorem from_box (v : FinPlace E) (B : Box E) (hx : ∀ i, B.Contains v (X i))
    (Z : ℝ) (hz : v.abv z ≤ exp Z) :
    ∃ P : Matrix (Fin (n+1)) (Fin (n+1)) E,
      liftRows n X z = P * rho n (Matrix.of B.b) ∧
      ∀ i j, v.abv (P i j) ≤ exp (Z + j.val * B.w 0 + ((n:ℝ)-j.val) * B.w 1) := by
  choose c hc he using hx
  have hx' : X = Matrix.of c * Matrix.of B.b := by
    ext i j
    have h := congrFun (he i) j
    simpa only [Matrix.mul_apply,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
  refine ⟨z • rho n (Matrix.of c),?_,?_⟩
  · rw [liftRows,hx',rho_mul,Matrix.smul_mul]
  intro i j
  have h := rho_limits v.abv (B.w 0) (B.w 1) 0 (sumCost_fin v) n (Matrix.of c)
    (fun k => by simpa only [sub_zero,Matrix.of_apply] using hc k 0)
    (fun k => by simpa only [sub_zero,Matrix.of_apply] using hc k 1) i j
  rw [Matrix.smul_apply,smul_eq_mul,map_mul,add_assoc,exp_add]
  exact mul_le_mul hz h (v.abv.nonneg _) (exp_pos _).le

theorem arch_power (v : AbsoluteValue E ℝ) (Y Z : ℝ)
    (hx : ∀ i j, v (X i j) ≤ exp Y) (hz : v z ≤ exp Z)
    (i j : Fin (n+1)) :
    v (liftRows n X z i j) ≤ exp (Z+n*(Y+log 2)) := by
  have h := rho_limits v (Y+log 2) (Y+log 2) (log 2) (sumCost_inf v) n X
    (fun k => by simpa only [add_sub_cancel_right] using hx k 0)
    (fun k => by simpa only [add_sub_cancel_right] using hx k 1) i j
  rw [liftRows,Matrix.smul_apply,smul_eq_mul,map_mul]
  refine (mul_le_mul hz h (v.nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.lift_independent
#print axioms Erdos137.PrimeSplit.from_box
#print axioms Erdos137.PrimeSplit.arch_power
