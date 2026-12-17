import UpQuotient
import ScalarSplitMetric

namespace Erdos137.Up
open Erdos137.Scalar.Frame Erdos137.Relative Matrix Real Finset NumberField
open scoped Classical
noncomputable section
variable {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
  {h k : ℕ} (e : Fin h ↪ J) (B : Matrix N N ℂ) (hb : B.det ≠ 0)

def pick (N : Type) : Matrix (Fin h) (N ⊕ J) ℂ :=
  fromCols 0 (Matrix.of fun i j => if j = e i then 1 else 0)

include hb
theorem pick_eq :
    pick e N * (form (blocks J B))⁻¹ * (pick e N)ᴴ = 1 := by
  rw [form_inv _ (blocks_det J B hb),← Matrix.mul_assoc,Matrix.mul_assoc _ (blocks J B)ᴴ,
    ← conjTranspose_mul]
  simp only [pick,blocks,fromCols_mul_fromBlocks,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,Matrix.mul_one,conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromCols_mul_fromRows,zero_add]
  ext i l
  simp [Matrix.mul_apply,Matrix.one_apply,e.injective.eq_iff,eq_comm]

theorem pick_disjoint (R : Matrix (Fin k) N ℂ) :
    embedMain J R * (form (blocks J B))⁻¹ * (pick e N)ᴴ = 0 := by
  rw [form_inv _ (blocks_det J B hb),← Matrix.mul_assoc,Matrix.mul_assoc _ (blocks J B)ᴴ,
    ← conjTranspose_mul]
  simp [pick,embedMain,blocks,fromCols_mul_fromBlocks,
    conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows]

theorem unit_disjoint (j : J) :
    unitRow J N j * (form (blocks J B))⁻¹ * (embedMain J (1 : Matrix N N ℂ))ᴴ = 0 := by
  rw [form_inv _ (blocks_det J B hb),← Matrix.mul_assoc,Matrix.mul_assoc _ (blocks J B)ᴴ,
    ← conjTranspose_mul]
  simp [unitRow,embedMain,blocks,fromCols_mul_fromBlocks,
    conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows]

theorem pick_unit (j : J) (hj : ∀ i, e i ≠ j) :
    unitRow J N j * (form (blocks J B))⁻¹ * (pick e N)ᴴ = 0 := by
  rw [form_inv _ (blocks_det J B hb),← Matrix.mul_assoc,Matrix.mul_assoc _ (blocks J B)ᴴ,
    ← conjTranspose_mul]
  simp only [unitRow,pick,blocks,fromCols_mul_fromBlocks,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,Matrix.mul_one,conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromCols_mul_fromRows,zero_add]
  ext i l
  simp [Matrix.mul_apply,hj,Ne.symm (hj l)]

omit hb

theorem stack_right {M : Type} [Fintype M] {d : ℕ} (V : Matrix (Fin d) M ℂ)
    (W : Matrix (Fin h) M ℂ) (R : Matrix (Fin k) M ℂ)
    (hv : V*Wᴴ=0) (hr : V*Rᴴ=0) : V*(stack W R)ᴴ=0 := by
  ext i j
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective j
  cases a with
  | inl a =>
    simpa only [stack,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,
      Equiv.symm_apply_apply,Matrix.zero_apply,fromRows_apply_inl] using congrFun (congrFun hv i) a
  | inr a =>
    simpa only [stack,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,
      Equiv.symm_apply_apply,Matrix.zero_apply,fromRows_apply_inr] using congrFun (congrFun hr i) a

variable {n : ℕ}
def earlier (n : ℕ) (hasMain : Bool) : Σ m, Matrix (Fin m) (Coordinates n J) ℂ :=
  if hasMain then ⟨_,stack (pick e (Fin (n+1))) (embedMain J (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))⟩
  else ⟨_,pick e (Fin (n+1))⟩

theorem earlier_good (b : Bool) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (ha : A.det ≠ 0) :
    let R := (earlier e n b).2
    (R * (form (blocks J A))⁻¹ * Rᴴ).det ≠ 0 := by
  have hp : (pick e (Fin (n+1)) * (form (blocks J A))⁻¹ * (pick e (Fin (n+1)))ᴴ).det ≠ 0 := by
    rw [pick_eq e A ha,det_one]
    exact one_ne_zero
  cases b
  · exact hp
  · exact ne_of_eq_of_ne (stack_det _ _ _ (pick_disjoint e A ha (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)))
      (mul_ne_zero hp (main_gram J A ha).1)

theorem earlier_free (b : Bool) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (ha : A.det ≠ 0)
    (j : J) (hj : ∀ i, e i ≠ j) :
    unitRow J (Fin (n+1)) j * (form (blocks J A))⁻¹ * (earlier e n b).2ᴴ = 0 := by
  cases b
  · exact pick_unit e A ha j hj
  · exact stack_right _ _ _ (pick_unit e A ha j hj) (unit_disjoint A ha j)

end
end Erdos137.Up
#print axioms Erdos137.Up.earlier_good
#print axioms Erdos137.Up.earlier_free
