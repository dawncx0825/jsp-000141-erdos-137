import ScalarFrameCarryBook
import UpLeafShare
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Pool
variable {T : Finset (FinPlace K)} {v : FinPlace K} {d a b : ℕ} {C ε : ℝ}

def amount (v : FinPlace K) (T : Finset (FinPlace K)) (n d a b : ℕ) :=
  log (modulus v T a b) + Shear.unitWidth n d v.resPrime.val

theorem amount_mul (r : ℕ) :
    amount v T n (r*d) (r*a) (r*b) = r * amount v T n d a b := by
  have h : modulus v T (r*a) (r*b) = (modulus v T a b)^r := by
    rw [modulus,modulus,mul_pow,← pow_mul,← pow_mul,mul_comm r a,mul_comm r b]
  rw [amount,h,Nat.cast_pow,Real.log_pow,amount,Shear.unitWidth,Shear.unitWidth,Nat.cast_mul]
  ring

theorem depth_mul (r : ℕ) (i : Places T) :
    depths T n (r*d) (r*a) (r*b) i = r * depths T n d a b i := by
  cases i <;> simp only [depths,Context.layers,orders,Sum.elim_inl,Sum.elim_inr] <;>
    split <;> ring

theorem depth_sum {P : Type} [Fintype P] (m : P → ℕ) {M : ℕ} (hm : ∑ l, m l = M)
    (i : Places T) :
    (∑ l, depths T n (m l*d) (m l*a) (m l*b) i) = depths T n (M*d) (M*a) (M*b) i := by
  simp_rw [depth_mul]
  rw [← Finset.sum_mul,hm]

open Erdos137.Up Erdos137.Scalar.Sink
variable {J : Type} [Fintype J] {Z : ℕ}

def count : Leaves J Z → ℕ
  | .inl _ => smallLeaves J Z
  | .inr _ => 1

def denom (J : Type) [Fintype J] (Z : ℕ) := (Z+1)*smallLeaves J Z

theorem count_pos (l : Leaves J Z) : 0 < count l := by
  cases l <;> simp only [count,smallLeaves] <;> positivity

theorem sum_count (J : Type) [Fintype J] (Z : ℕ) :
    (∑ l : Leaves J Z, count l) = denom J Z := by
  rw [Fintype.sum_sum_type]
  simp only [count,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,denom]
  ring

theorem weight_count (l : Leaves J Z) : portion l * (denom J Z : ℝ) = count l := by
  have h : 0 < smallLeaves J Z := by unfold smallLeaves;positivity
  cases l <;> simp only [portion,denom,count,Nat.cast_mul,Nat.cast_add,Nat.cast_one] <;>
    field_simp

theorem portion_amount (l : Leaves J Z) :
    amount v T n (count l*d) (count l*a) (count l*b) =
      portion l * amount v T n (denom J Z*d) (denom J Z*a) (denom J Z*b) := by
  rw [amount_mul,amount_mul (denom J Z),← mul_assoc,weight_count]

end Pool

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
