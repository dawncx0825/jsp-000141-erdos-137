import GeomCommon

/- Reflection exchanges the two endpoint orders. Both triangular
   Cholesky factors are constructed on the original index type. -/
noncomputable section
namespace Erdos137.Relative.Joint.Endpoint
open Finset Matrix Real
open scoped Classical Matrix
variable {I : Type} [Fintype I] (P : Endpoint I)

theorem trichotomy {i j : I} (h : P.D.block i j) :
    j ∈ P.D.later i ∨ i = j ∨ i ∈ P.D.later j := by
  rcases lt_trichotomy (P.D.rank i) (P.D.rank j) with e|e|e
  · exact Or.inl (P.D.mem.mpr ⟨h,e⟩)
  · exact Or.inr (Or.inl (P.D.inj i j h e))
  · exact Or.inr (Or.inr (P.D.mem.mpr ⟨P.D.equiv.symm h,e⟩))

theorem reverse_lt {i j : I} (h : j ∈ P.D.later i) :
    P.m j - P.D.rank j < P.m i - P.D.rank i := by
  linarith only [P.pos i,P.sep i j h]

def reversed : OrderLine I where
  block := P.D.block
  equiv := P.D.equiv
  rank i := P.m i - P.D.rank i
  inj i j h e := by
    rcases P.trichotomy h with a|a|a
    · exact ((P.reverse_lt a).ne e.symm).elim
    · exact a
    · exact ((P.reverse_lt a).ne e).elim

theorem reversed_iff {i j : I} : j ∈ P.reversed.later i ↔ i ∈ P.D.later j := by
  constructor
  · intro h
    have he := (P.reversed.mem.mp h).2
    rcases P.trichotomy (P.reversed.mem.mp h).1 with a|a|a
    · exact ((P.reverse_lt a).asymm he).elim
    · subst j; exact (lt_irrefl _ he).elim
    · exact a
  · intro h
    exact P.reversed.mem.mpr ⟨P.D.equiv.symm (P.D.mem.mp h).1,P.reverse_lt h⟩

def mirror : Endpoint I where
  D := P.reversed
  m := P.m
  pos := P.pos
  sep i j h := by
    change P.m i - P.D.rank i < P.m j - P.D.rank j - P.m j
    linarith only [P.sep j i (P.reversed_iff.mp h)]

theorem next_iff {i j : I} : j ∈ P.mirror.D.later i ↔ i ∈ P.D.later j := P.reversed_iff

def perturb : Matrix I I ℝ := Matrix.of fun i j => if P.D.block i j then P.m j else 0

theorem mirror_B : P.mirror.B = P.perturb - P.B := by
  ext i j
  simp only [B,Y,Matrix.add_apply,Matrix.sub_apply,Matrix.of_apply,perturb,P.mirror.D.earlier,
    P.D.earlier,P.next_iff]
  change (diagonal (fun k => P.m k - P.D.rank k)) i j +
    (if i ∈ P.D.later j then P.m j else 0) = _
  by_cases he : i = j
  · subst j
    simp [P.D.irrefl,P.D.equiv.refl]
  rw [diagonal_apply_ne _ he,diagonal_apply_ne _ he]
  by_cases h : P.D.block i j
  · rcases P.trichotomy h with a|a|a
    · have hn : i ∉ P.D.later j := fun b => P.D.irrefl i (P.D.trans a b)
      simp [a,hn,h]
    · exact (he a).elim
    · have hn : j ∉ P.D.later i := fun b => P.D.irrefl j (P.D.trans a b)
      simp [a,hn,h]
  · have h' : ¬ P.D.block j i := fun e => h (P.D.equiv.symm e)
    simp [P.D.mem,h,h']

theorem perturb_entry (i j : I) :
    (P.metric * P.perturb) i j = if P.D.block i j then P.m i * P.m j else 0 := by
  have hm : (∑ k, P.metric i k) = P.m i := by
    simpa [mulVec,dotProduct] using congrFun P.row_sum i
  rw [Matrix.mul_apply]
  by_cases h : P.D.block i j
  · rw [ite_eq_left h,← hm,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : P.metric i k = 0
    · rw [hk,zero_mul,zero_mul]
    · have hj := P.D.equiv.trans (P.D.equiv.symm (P.within_metric hk)) h
      simp [perturb,hj]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : P.metric i k = 0
    · rw [hk,zero_mul]
    · have hj : ¬ P.D.block k j := fun e => h (P.D.equiv.trans (P.within_metric hk) e)
      simp [perturb,hj]

theorem perturb_symm : P.metric * P.perturb = P.perturbᵀ * P.metric := by
  have h : P.metric * P.perturb = (P.metric * P.perturb)ᵀ := by
    ext i j
    rw [transpose_apply,P.perturb_entry,P.perturb_entry,mul_comm]
    have he : P.D.block j i ↔ P.D.block i j := ⟨P.D.equiv.symm,P.D.equiv.symm⟩
    simp [he]
  rwa [transpose_mul,P.metric_symm] at h

theorem shared : P.metric = P.mirror.metric := by
  refine P.mirror.unique P.metric P.within_metric ?_ P.row_sum
  rw [P.mirror_B,Matrix.mul_sub,transpose_sub,Matrix.sub_mul,P.perturb_symm,P.intertwine]

def factor : Matrix I I ℝ := diagonal (fun i => √(P.pivot i)) * P.T

theorem factor_diag (i : I) : P.factor i i = √(P.pivot i) := by
  rw [factor,diagonal_mul,T_row,OrderLine.diagonal,mul_one]

theorem factor_apply (i j : I) : P.factor i j = √(P.pivot i) * P.T i j :=
  diagonal_mul _ _ _ _

theorem factor_support {i j : I} (h : P.factor i j ≠ 0) : i = j ∨ j ∈ P.D.later i := by
  rw [P.factor_apply] at h
  exact P.T_support (right_ne_zero_of_mul h)

theorem gram : P.factorᵀ * P.factor = P.metric := by
  have hd : diagonal (fun i => √(P.pivot i)) * diagonal (fun i => √(P.pivot i)) =
      diagonal P.pivot := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (P.pivot_pos i).le
  rw [factor,transpose_mul,diagonal_transpose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal _),hd,← Matrix.mul_assoc,metric]

theorem common : P.factorᵀ * P.factor = P.mirror.factorᵀ * P.mirror.factor := by
  rw [P.gram,P.mirror.gram,P.shared]

end Erdos137.Relative.Joint.Endpoint
#print axioms Erdos137.Relative.Joint.Endpoint.shared
#print axioms Erdos137.Relative.Joint.Endpoint.common
