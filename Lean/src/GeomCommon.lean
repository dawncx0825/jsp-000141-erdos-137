import GeomResidue

/- Uniqueness of the common metric on all blocks. Diagonalisation is
   performed using explicit dual matrices, also when eigenvalues agree
   on unrelated blocks. -/
noncomputable section
namespace Erdos137.Relative.Joint.Endpoint
open Finset Matrix
open scoped Classical Matrix
variable {I : Type} [Fintype I] (P : Endpoint I)

def Within (A : Matrix I I ℝ) := ∀ ⦃i j⦄, A i j ≠ 0 → P.D.block i j

theorem within_mul {A B : Matrix I I ℝ} (ha : P.Within A) (hb : P.Within B) :
    P.Within (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hij
  exact P.D.equiv.trans (ha (left_ne_zero_of_mul hk)) (hb (right_ne_zero_of_mul hk))

theorem within_transpose {A : Matrix I I ℝ} (ha : P.Within A) :
    P.Within Aᵀ := fun _ _ h => P.D.equiv.symm (ha h)

theorem within_diag (d : I → ℝ) : P.Within (diagonal d) := by
  intro i j h
  by_cases he : i = j
  · subst j; exact P.D.equiv.refl _
  · exact (h (diagonal_apply_ne _ he)).elim

theorem within_T : P.Within P.T := by
  intro i j h
  rcases P.T_support h with e|e
  · subst j; exact P.D.equiv.refl _
  · exact (P.D.mem.mp e).1

theorem within_R : P.Within P.R := by
  intro i j h
  rcases P.R_support h with e|e
  · subst j; exact P.D.equiv.refl _
  · exact (P.D.mem.mp e).1

def pivot (i : I) :=
  P.m i * (∏ k ∈ P.D.rev.later i, P.ratio i k) / (∑ j, P.T i j)

theorem pivot_pos (i : I) : 0 < P.pivot i :=
  div_pos (mul_pos (P.pos i) (prod_pos fun _ h => zero_lt_one.trans (P.past h))) (P.T_sum_pos i)

def metric := P.Tᵀ * diagonal P.pivot * P.T

theorem within_metric : P.Within P.metric :=
  P.within_mul (P.within_mul (P.within_transpose P.within_T) (P.within_diag _)) P.within_T

theorem metric_symm : P.metricᵀ = P.metric := by
  simp only [metric,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem trace_le : P.metric.trace ≤ 2 * ∑ i, P.pivot i := by
  have he : P.metric.trace = ∑ i, ∑ j, P.pivot j * P.T j i ^ 2 := by
    unfold Matrix.trace
    refine sum_congr rfl fun i _ => ?_
    change (P.Tᵀ * diagonal P.pivot * P.T) i i = _
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [mul_diagonal,transpose_apply]; ring
  rw [he,sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (P.T_sq i) (P.pivot_pos i).le

theorem Y_symm : P.Yᵀ = P.Y := diagonal_transpose _

theorem intertwine : P.metric * P.B = P.Bᵀ * P.metric := by
  have hl : P.Bᵀ * P.Tᵀ = P.Tᵀ * P.Y := by
    rw [← transpose_mul,P.left_eig,transpose_mul,P.Y_symm]
  have hd : diagonal P.pivot * P.Y = P.Y * diagonal P.pivot := by
    ext i j
    by_cases h : i = j
    · subst j; rw [diagonal_mul,mul_diagonal,mul_comm]
    · simp [mul_diagonal,Y,h]
  rw [metric,Matrix.mul_assoc _ P.T P.B,P.left_eig,← Matrix.mul_assoc P.Bᵀ,
    ← Matrix.mul_assoc P.Bᵀ,hl,Matrix.mul_assoc P.Tᵀ P.Y,← hd]
  simp only [Matrix.mul_assoc]

theorem diagonal_payment : diagonal P.pivot *ᵥ P.T *ᵥ 1 = P.Rᵀ *ᵥ P.m := by
  ext i
  rw [mulVec_diagonal]
  have ht : (P.T *ᵥ 1) i = ∑ j, P.T i j := by simp [mulVec,dotProduct]
  rw [ht,pivot,div_mul_cancel₀ _ (P.T_sum_pos i).ne',← P.R_total]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem row_sum : P.metric *ᵥ 1 = P.m := by
  rw [metric,← mulVec_mulVec,← mulVec_mulVec,P.diagonal_payment,mulVec_mulVec,
    ← transpose_mul,P.inverse,transpose_one,one_mulVec]

theorem unique (A : Matrix I I ℝ) (ha : P.Within A)
    (he : A * P.B = P.Bᵀ * A) (hm : A *ᵥ 1 = P.m) : A = P.metric := by
  let C := P.Rᵀ * A * P.R
  have hc : P.Within C :=
    P.within_mul (P.within_mul (P.within_transpose P.within_R) ha) P.within_R
  have hcomm : P.Y * C = C * P.Y := by
    have hl : P.Y * P.Rᵀ = P.Rᵀ * P.Bᵀ := by
      rw [← transpose_mul,P.right_eig,transpose_mul,P.Y_symm]
    unfold C
    rw [← Matrix.mul_assoc P.Y,← Matrix.mul_assoc P.Y,hl,Matrix.mul_assoc P.Rᵀ P.Bᵀ,← he]
    simp only [Matrix.mul_assoc,P.right_eig]
  have hzero (i j : I) (hn : i ≠ j) : C i j = 0 := by
    by_contra hh
    have e := congrArg (fun M : Matrix I I ℝ => M i j) hcomm
    dsimp only [Y] at e
    rw [diagonal_mul,mul_diagonal,mul_comm] at e
    exact hn (P.D.inj i j (hc hh) (mul_left_cancel₀ hh e))
  have hpay : C *ᵥ P.T *ᵥ 1 = diagonal P.pivot *ᵥ P.T *ᵥ 1 := by
    rw [P.diagonal_payment,mulVec_mulVec]
    unfold C
    rw [Matrix.mul_assoc _ P.R,P.inverse,Matrix.mul_one,← mulVec_mulVec,hm]
  have heq : C = diagonal P.pivot := by
    ext i j
    by_cases h : i = j
    · subst j
      have e := congrFun hpay i
      rw [mulVec_diagonal] at e
      have ec : (C *ᵥ P.T *ᵥ 1) i = C i i * (P.T *ᵥ 1) i := by
        unfold mulVec dotProduct
        rw [sum_eq_single i]
        · intro b _ hb; exact mul_eq_zero_of_left (hzero i b hb.symm) _
        · simp
      have hn : (P.T *ᵥ 1) i ≠ 0 := by simpa [mulVec,dotProduct] using (P.T_sum_pos i).ne'
      rw [ec] at e
      rw [diagonal_apply_eq,mul_right_cancel₀ hn e]
    · rw [hzero i j h,diagonal_apply_ne _ h]
  rw [metric,← heq]
  unfold C
  rw [← Matrix.mul_assoc P.Tᵀ,← Matrix.mul_assoc P.Tᵀ,← transpose_mul,P.inverse,
    transpose_one,Matrix.one_mul,Matrix.mul_assoc,P.inverse,Matrix.mul_one]

end Erdos137.Relative.Joint.Endpoint
#print axioms Erdos137.Relative.Joint.Endpoint.trace_le
#print axioms Erdos137.Relative.Joint.Endpoint.row_sum
#print axioms Erdos137.Relative.Joint.Endpoint.unique
