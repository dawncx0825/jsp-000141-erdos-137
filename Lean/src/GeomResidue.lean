import GeomEigenRows

/- Triangular eigenvectors for strictly separated bands in S A.6.
   The two elementary recurrences prove the left and right eigenvalue
   equations. This avoids a rational function limit at each pole. -/
noncomputable section
namespace Erdos137.Relative.Joint

open Finset Matrix
open scoped Classical Matrix
variable {I : Type} [Fintype I]

structure Endpoint (I : Type) [Fintype I] where
  D : OrderLine I
  m : I → ℝ
  pos : ∀ i, 0 < m i
  sep : ∀ i j, j ∈ D.later i → D.rank i < D.rank j - m j

namespace Endpoint
variable (P : Endpoint I)

def ratio (i j : I) := 1 + P.m j / (P.D.rank i - P.D.rank j)

theorem future {i j : I} (h : j ∈ P.D.later i) : 0 < P.ratio i j ∧ P.ratio i j < 1 := by
  have hd : P.D.rank i - P.D.rank j < 0 := sub_neg.mpr (P.D.mem.mp h).2
  unfold ratio
  constructor
  · suffices -1 < P.m j / (P.D.rank i - P.D.rank j) by linarith only [this]
    rw [lt_div_iff_of_neg hd]
    linarith only [P.sep i j h]
  · exact add_lt_of_neg_right _ (div_neg_of_pos_of_neg (P.pos j) hd)

theorem past {i j : I} (h : j ∈ P.D.rev.later i) : 1 < P.ratio i j :=
  lt_add_of_pos_right _ (div_pos (P.pos j) (sub_pos.mpr (P.D.mem.mp (P.D.earlier.mp h)).2))

def T : Matrix I I ℝ := Matrix.of (P.D.row P.ratio)
def S : Matrix I I ℝ := Matrix.of (P.D.rev.row P.ratio)
def R : Matrix I I ℝ := Matrix.of fun i j => P.m j * P.S j i / P.m i
def Y : Matrix I I ℝ := diagonal P.D.rank
def B : Matrix I I ℝ := P.Y + Matrix.of fun i j => if i ∈ P.D.rev.later j then P.m j else 0

theorem T_row (i j : I) : P.T i j = P.D.row P.ratio i j := rfl
theorem S_row (i j : I) : P.S i j = P.D.rev.row P.ratio i j := rfl

theorem R_entry (i j : I) : P.m i * P.R i j = P.m j * P.S j i := by
  change P.m i * (_ / P.m i) = _
  rw [mul_div_cancel₀ _ (P.pos i).ne']

theorem T_total (i : I) : (∑ j, P.T i j) = ∏ j ∈ P.D.later i, P.ratio i j :=
  P.D.total _ _

theorem R_total (j : I) :
    (∑ i, P.m i * P.R i j) = P.m j * ∏ k ∈ P.D.rev.later j, P.ratio j k := by
  simp_rw [P.R_entry,← mul_sum,P.S_row,P.D.rev.total]

theorem T_sum_pos (i : I) : 0 < ∑ j, P.T i j := by
  rw [P.T_total]
  exact prod_pos fun _ h => (P.future h).1

theorem T_neg {i j : I} (h : j ≠ i) : P.T i j ≤ 0 := by
  by_cases hj : j ∈ P.D.later i
  · rw [T_row,P.D.after _ hj,OrderLine.piece]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (P.future hj).2.le)
      (prod_nonneg fun _ hk => (P.future (mem_filter.mp hk).1).1.le)
  · simp [T_row,OrderLine.row,h.symm,hj]

theorem T_sq (i : I) : ∑ j, (P.T i j)^2 ≤ 2 := by
  have he := P.T_sum_pos i
  rw [← add_sum_erase _ _ (mem_univ i),T_row,OrderLine.diagonal] at he
  have hf : 0 ≤ ∑ j ∈ univ.erase i, -P.T i j :=
    sum_nonneg fun _ h => neg_nonneg.mpr (P.T_neg (mem_erase.mp h).1)
  have hg := Finset.sum_sq_le_sq_sum_of_nonneg (f := fun j => -P.T i j) (s := univ.erase i)
    (fun _ h => neg_nonneg.mpr (P.T_neg (mem_erase.mp h).1))
  simp only [neg_sq,sum_neg_distrib] at hg hf
  rw [← add_sum_erase _ _ (mem_univ i),T_row,OrderLine.diagonal]
  nlinarith only [he,hf,hg]

theorem recT (i j : I) :
    (P.D.rank i - P.D.rank j) * P.T i j = P.m j * (∑ k ∈ P.D.rev.later j, P.T i k) := by
  by_cases h : j ∈ P.D.later i
  · have hd := (sub_neg.mpr (P.D.mem.mp h).2).ne
    rw [P.T_row,P.D.after _ h,OrderLine.piece]
    simp_rw [P.T_row,P.D.partial_total _ h]
    rw [ratio,add_sub_cancel_left,← mul_assoc,mul_div_cancel₀ _ hd]
  have hs : (∑ k ∈ P.D.rev.later j, P.T i k) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    by_contra hn
    rcases P.D.support P.ratio hn with e|e
    · subst k; exact h (P.D.earlier.mp hk)
    · exact h (P.D.trans e (P.D.earlier.mp hk))
  rw [hs,mul_zero]
  by_cases hij : i = j
  · simp [hij]
  · simp [T_row,OrderLine.row,h,hij]

theorem recS (i j : I) :
    (P.D.rank j - P.D.rank i) * P.S j i = P.m i * (∑ k ∈ P.D.later i, P.S j k) := by
  have he : P.D.rev.rev.later i = P.D.later i := by
    ext k
    rw [P.D.rev.earlier,P.D.earlier]
  by_cases h : i ∈ P.D.rev.later j
  · have hd := (sub_pos.mpr (P.D.mem.mp (P.D.earlier.mp h)).2).ne'
    rw [P.S_row,P.D.rev.after _ h,OrderLine.piece]
    simp_rw [P.S_row,← he,P.D.rev.partial_total _ h]
    rw [ratio,add_sub_cancel_left,← mul_assoc,mul_div_cancel₀ _ hd]
  have hs : (∑ k ∈ P.D.later i, P.S j k) = 0 := by
    rw [← he]
    refine sum_eq_zero fun k hk => ?_
    by_contra hn
    rcases P.D.rev.support P.ratio hn with e|e
    · subst k; exact h (P.D.rev.earlier.mp hk)
    · exact h (P.D.rev.trans e (P.D.rev.earlier.mp hk))
  rw [hs,mul_zero]
  by_cases hij : j = i
  · simp [hij]
  · simp [S_row,OrderLine.row,h,hij]

theorem left_eig : P.T * P.B = P.Y * P.T := by
  rw [B,Matrix.mul_add]
  ext i j
  rw [Matrix.add_apply,Y,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.mul_apply]
  simp only [Matrix.of_apply,mul_ite,mul_zero,← sum_filter]
  have he : univ.filter (fun k => k ∈ P.D.rev.later j) = P.D.rev.later j := by ext; simp
  rw [he,← sum_mul]
  linarith only [P.recT i j]

theorem right_eig : P.B * P.R = P.R * P.Y := by
  rw [B,Matrix.add_mul]
  ext i j
  rw [Matrix.add_apply,Y,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.mul_apply]
  simp only [Matrix.of_apply,P.D.earlier,ite_mul,zero_mul,← sum_filter]
  have he : univ.filter (fun k => k ∈ P.D.later i) = P.D.later i := by ext; simp
  rw [he]
  simp_rw [P.R_entry,← mul_sum]
  apply mul_left_cancel₀ (P.pos i).ne'
  linarith only [congrArg (fun t => t * (P.D.rank j-P.D.rank i)) (P.R_entry i j),
    congrArg (fun t => P.m j * t) (P.recS i j)]

theorem T_support {i j : I} (h : P.T i j ≠ 0) : i = j ∨ j ∈ P.D.later i :=
  P.D.support _ h

theorem R_support {i j : I} (h : P.R i j ≠ 0) : i = j ∨ j ∈ P.D.later i := by
  have hs : P.S j i ≠ 0 := fun hs => h (by simp [R,hs])
  rcases P.D.rev.support P.ratio hs with e|e
  · exact Or.inl e.symm
  · exact Or.inr (P.D.earlier.mp e)

theorem support {i j : I} (h : (P.T * P.R) i j ≠ 0) : i = j ∨ j ∈ P.D.later i := by
  rw [Matrix.mul_apply] at h
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h
  rcases P.T_support (left_ne_zero_of_mul hk) with e|e
  · subst k; exact P.R_support (right_ne_zero_of_mul hk)
  rcases P.R_support (right_ne_zero_of_mul hk) with a|a
  · subst k; exact Or.inr e
  · exact Or.inr (P.D.trans e a)

theorem dual : P.T * P.R = 1 := by
  have hc : P.Y * (P.T * P.R) = P.T * P.R * P.Y := by
    rw [← Matrix.mul_assoc,← P.left_eig,Matrix.mul_assoc,P.right_eig,Matrix.mul_assoc]
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq,Matrix.mul_apply,sum_eq_single i]
    · rw [T_row,OrderLine.diagonal,one_mul,R,Matrix.of_apply,S_row,OrderLine.diagonal,
        mul_one,div_self (P.pos i).ne']
    · intro k _ hk
      by_contra hn
      have e := (P.T_support (left_ne_zero_of_mul hn)).resolve_left (Ne.symm hk)
      have a := (P.R_support (right_ne_zero_of_mul hn)).resolve_left hk
      exact P.D.irrefl i (P.D.trans e a)
    · simp
  rw [Matrix.one_apply_ne h]
  by_contra hn
  have hr := (P.D.mem.mp ((P.support hn).resolve_left h)).2.ne
  have he := congrArg (fun M : Matrix I I ℝ => M i j) hc
  dsimp only [Y] at he
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm] at he
  exact hr (mul_left_cancel₀ hn he)

theorem inverse : P.R * P.T = 1 := mul_eq_one_comm.mp P.dual

end Endpoint
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Endpoint.T_sq
#print axioms Erdos137.Relative.Joint.Endpoint.dual
#print axioms Erdos137.Relative.Joint.Endpoint.inverse

