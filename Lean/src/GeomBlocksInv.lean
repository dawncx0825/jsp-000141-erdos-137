import GeomBlocks

/- Triangular block inverses and the two normalized node matrices. -/
noncomputable section
namespace Erdos137.Relative.Joint.Endpoint
open Finset Matrix Real
open scoped Classical Matrix
variable {I : Type} [Fintype I] (P : Endpoint I)

def back : Matrix I I ℝ := P.R * diagonal (fun i => (√(P.pivot i))⁻¹)

theorem back_diag (i : I) : P.back i i = (√(P.pivot i))⁻¹ := by
  rw [back,mul_diagonal,R,Matrix.of_apply,S_row,OrderLine.diagonal,mul_one,
    div_self (P.pos i).ne',one_mul]

theorem back_support {i j : I} (h : P.back i j ≠ 0) : i = j ∨ j ∈ P.D.later i := by
  rw [back,mul_diagonal] at h
  exact P.R_support (left_ne_zero_of_mul h)

theorem factor_back : P.factor * P.back = 1 := by
  rw [factor,back,Matrix.mul_assoc,← Matrix.mul_assoc P.T,P.dual,Matrix.one_mul,
    diagonal_mul_diagonal]
  have h (i : I) : √(P.pivot i) * (√(P.pivot i))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (P.pivot_pos i)).ne'
  simp only [h,diagonal_one]

namespace Split
variable {P} (s : P.Split)

def take (A B : Matrix I I ℝ) : Matrix I I ℝ := Matrix.of fun i j =>
  if s.pos i ↔ s.pos j then (if s.pos i then B i j else A i j) else 0

theorem take_one : s.take 1 1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j; simp [take]
  · simp [take,h]

theorem take_mul {A B C D : Matrix I I ℝ} (ha : ∀ i j, s.pos i → ¬s.pos j → A i j = 0)
    (hb : ∀ i j, ¬s.pos i → s.pos j → B i j = 0)
    (hc : ∀ i j, s.pos i → ¬s.pos j → C i j = 0)
    (hd : ∀ i j, ¬s.pos i → s.pos j → D i j = 0) :
    s.take A B * s.take C D = s.take (A*C) (B*D) ∧
    s.take B A * s.take D C = s.take (B*D) (A*C) := by
  constructor
  · ext i j
    rw [Matrix.mul_apply]
    by_cases hi : s.pos i <;> by_cases hj : s.pos j
    · simp only [take,of_apply,hi,hj,iff_self,ite_true,Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : s.pos k
      · simp [hk]
      · simp [hk,hd k j hk hj]
    · simp (config := {contextual := true}) [take,hi,hj]
    · simp (config := {contextual := true}) [take,hi,hj]
    · simp only [take,of_apply,hi,hj,iff_self,ite_true,ite_false,Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : s.pos k
      · simp [hk,hc k j hk hj]
      · simp [hk]
  · ext i j
    rw [Matrix.mul_apply]
    by_cases hi : s.pos i <;> by_cases hj : s.pos j
    · simp only [take,of_apply,hi,hj,iff_self,ite_true,Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : s.pos k
      · simp [hk]
      · simp [hk,ha i k hi hk]
    · simp (config := {contextual := true}) [take,hi,hj]
    · simp (config := {contextual := true}) [take,hi,hj]
    · simp only [take,of_apply,hi,hj,iff_self,ite_true,ite_false,Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : s.pos k
      · simp [hk,hb i k hi hk]
      · simp [hk]

def U := s.take P.back P.mirror.back
def W := s.take P.mirror.back P.back

theorem back_zero {i j : I} (hi : s.pos i) (hj : ¬s.pos j) : P.back i j = 0 := by
  by_contra h
  rcases P.back_support h with a|a
  · subst j; exact hj hi
  · exact hj (s.mono a hi)

theorem back_reverse_zero {i j : I} (hi : ¬s.pos i) (hj : s.pos j) : P.mirror.back i j = 0 := by
  by_contra h
  rcases P.mirror.back_support h with a|a
  · subst j; exact hi hj
  · exact hi (s.mono (P.next_iff.mp a) hj)

theorem inverses : s.V * s.U = 1 ∧ s.L * s.W = 1 := by
  have h := s.take_mul (fun _ _ => s.forward_zero) (fun _ _ => s.reverse_zero)
    (fun _ _ => s.back_zero) (fun _ _ => s.back_reverse_zero)
  rw [P.factor_back,P.mirror.factor_back,s.take_one] at h
  exact h

theorem VU : s.V * s.U = 1 := s.inverses.1
theorem UV : s.U * s.V = 1 := mul_eq_one_comm.mp s.VU
theorem WL : s.W * s.L = 1 := mul_eq_one_comm.mp s.inverses.2

def C := -(s.X * s.U)
def T := s.L * s.U

theorem C_symm : s.Cᵀ = s.C := by
  have he := congrArg (fun a => s.Uᵀ * a * s.U) s.symmetry
  have h : s.Uᵀ * s.Vᵀ = 1 := by rw [← transpose_mul,s.VU,transpose_one]
  rw [← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc _ _ s.U,Matrix.mul_assoc s.Xᵀ,s.VU,Matrix.mul_one] at he
  rw [C,transpose_neg,transpose_mul,he]

theorem jacobi : s.Cᵀ * s.C + s.Tᵀ * s.T = 1 := by
  rw [C,T,transpose_neg,neg_mul_neg,transpose_mul,transpose_mul]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_add,
    ← s.projection,← Matrix.mul_assoc,← transpose_mul,s.VU,transpose_one,
    Matrix.one_mul,s.VU]

theorem T_left : s.V * s.W * s.T = 1 := by
  rw [T,Matrix.mul_assoc,← Matrix.mul_assoc s.W,s.WL,Matrix.one_mul,s.VU]

end Split
end Erdos137.Relative.Joint.Endpoint
#print axioms Erdos137.Relative.Joint.Endpoint.Split.inverses
#print axioms Erdos137.Relative.Joint.Endpoint.Split.C_symm
#print axioms Erdos137.Relative.Joint.Endpoint.Split.jacobi
#print axioms Erdos137.Relative.Joint.Endpoint.Split.T_left
