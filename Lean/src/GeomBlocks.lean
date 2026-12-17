import GeomMirror

/- Signed decomposition without an abstract Cholesky theorem.
   Split the two triangular factors into the first sign block V,
   the opposite block L and the off-diagonal part X. -/
noncomputable section
namespace Erdos137.Relative.Joint.Endpoint
open Finset Matrix Real
open scoped Classical Matrix
variable {I : Type} [Fintype I] (P : Endpoint I)

structure Split where
  pos : I → Prop
  mono : ∀ ⦃i j⦄, j ∈ P.D.later i → pos i → pos j

namespace Split
variable {P} (s : P.Split)

def head : Matrix I I ℝ := Matrix.of fun i j =>
  if s.pos i then P.mirror.factor i j else P.factor i j

def tail : Matrix I I ℝ := Matrix.of fun i j =>
  if s.pos i then P.factor i j else P.mirror.factor i j

def V : Matrix I I ℝ := Matrix.of fun i j => if s.pos i ↔ s.pos j then s.head i j else 0
def X : Matrix I I ℝ := Matrix.of fun i j => if s.pos i ↔ s.pos j then 0 else s.head i j
def L : Matrix I I ℝ := Matrix.of fun i j => if s.pos i ↔ s.pos j then s.tail i j else 0

theorem forward_zero {i j : I} (hi : s.pos i) (hj : ¬s.pos j) : P.factor i j = 0 := by
  by_contra h
  rcases P.factor_support h with a|a
  · subst j; exact hj hi
  · exact hj (s.mono a hi)

theorem reverse_zero {i j : I} (hi : ¬s.pos i) (hj : s.pos j) : P.mirror.factor i j = 0 := by
  by_contra h
  rcases P.mirror.factor_support h with a|a
  · subst j; exact hi hj
  · exact hi (s.mono (P.next_iff.mp a) hj)


private theorem sum_entry (A B : Matrix I I ℝ) (i j : I) :
    (Aᵀ * B) i j = ∑ k, A k i * B k j := by simp [Matrix.mul_apply]

theorem VV (i j : I) :
    (s.Vᵀ * s.V) i j = if s.pos i ↔ s.pos j then P.metric i j else 0 := by
  by_cases h : s.pos i ↔ s.pos j
  · rw [ite_eq_left h]
    by_cases hi : s.pos i
    · have hj := h.mp hi
      rw [← P.mirror.gram.trans P.shared.symm,sum_entry,sum_entry]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : s.pos k
      · simp [V,head,hi,hj,hk]
      · simp [V,hi,hj,hk,s.reverse_zero hk hi]
    · have hj : ¬s.pos j := fun e => hi (h.mpr e)
      rw [← P.gram,sum_entry,sum_entry]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : s.pos k
      · simp [V,hi,hj,hk,s.forward_zero hk hi]
      · simp [V,head,hi,hj,hk]
  · rw [ite_eq_right h,sum_entry]
    refine sum_eq_zero fun k _ => ?_
    by_cases e : s.pos k ↔ s.pos i
    · have e' : ¬(s.pos k ↔ s.pos j) := fun a => h (e.symm.trans a)
      simp [V,e']
    · simp [V,e]

theorem VX (i j : I) :
    (s.Vᵀ * s.X) i j = if s.pos i ↔ s.pos j then 0 else P.metric i j := by
  by_cases h : s.pos i ↔ s.pos j
  · rw [ite_eq_left h,sum_entry]
    refine sum_eq_zero fun k _ => ?_
    by_cases e : s.pos k ↔ s.pos i
    · have e' := e.trans h
      simp [X,e']
    · simp [V,e]
  · rw [ite_eq_right h]
    by_cases hi : s.pos i
    · have hj : ¬s.pos j := fun e => h (iff_of_true hi e)
      rw [← P.mirror.gram.trans P.shared.symm,sum_entry,sum_entry]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : s.pos k
      · simp [V,X,head,hi,hj,hk]
      · simp [V,hi,hk,s.reverse_zero hk hi]
    · have hj : s.pos j := by by_contra e; exact h (iff_of_false hi e)
      rw [← P.gram,sum_entry,sum_entry]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : s.pos k
      · simp [V,hi,hk,s.forward_zero hk hi]
      · simp [V,X,head,hi,hj,hk]

theorem projection : s.Vᵀ * s.V = s.Xᵀ * s.X + s.Lᵀ * s.L := by
  ext i j
  rw [s.VV,Matrix.add_apply,sum_entry,sum_entry,← sum_add_distrib]
  by_cases h : s.pos i ↔ s.pos j
  · rw [ite_eq_left h]
    by_cases hi : s.pos i
    · have hj := h.mp hi
      rw [← P.gram,sum_entry]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : s.pos k <;> simp [X,L,head,tail,hi,hj,hk]
    · have hj : ¬s.pos j := fun e => hi (h.mpr e)
      rw [← P.mirror.gram.trans P.shared.symm,sum_entry]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : s.pos k <;> simp [X,L,head,tail,hi,hj,hk]
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun k _ => ?_
    by_cases e : s.pos k ↔ s.pos i
    · have e' : ¬(s.pos k ↔ s.pos j) := fun a => h (e.symm.trans a)
      simp only [X,L,of_apply,ite_eq_left e,ite_eq_right e',zero_mul,mul_zero,add_zero]
    · have e' : s.pos k ↔ s.pos j := by tauto
      simp only [X,L,of_apply,ite_eq_right e,ite_eq_left e',zero_mul,mul_zero,add_zero]

theorem symmetry : s.Vᵀ * s.X = s.Xᵀ * s.V := by
  have he : s.Vᵀ * s.X = (s.Vᵀ * s.X)ᵀ := by
    ext i j
    have e : (s.pos j ↔ s.pos i) ↔ (s.pos i ↔ s.pos j) := iff_comm
    rw [transpose_apply,s.VX,s.VX]
    have h : P.metric j i = P.metric i j := congrArg (fun A : Matrix I I ℝ => A i j) P.metric_symm
    by_cases g : s.pos i ↔ s.pos j
    · rw [ite_eq_left g,ite_eq_left (e.mpr g)]
    · rw [ite_eq_right g,ite_eq_right (mt e.mp g),h]
  rwa [transpose_mul,transpose_transpose] at he

theorem metric : P.metric = s.Vᵀ * s.V + s.Vᵀ * s.X := by
  ext i j
  rw [Matrix.add_apply,s.VV,s.VX]
  split <;> simp

theorem trace : (s.Vᵀ * s.V).trace = P.metric.trace := by
  unfold Matrix.trace
  refine sum_congr rfl fun i _ => ?_
  change (s.Vᵀ * s.V) i i = P.metric i i
  simp [s.VV]

end Split
end Erdos137.Relative.Joint.Endpoint
#print axioms Erdos137.Relative.Joint.Endpoint.Split.projection
#print axioms Erdos137.Relative.Joint.Endpoint.Split.symmetry
#print axioms Erdos137.Relative.Joint.Endpoint.Split.metric
#print axioms Erdos137.Relative.Joint.Endpoint.Split.trace
