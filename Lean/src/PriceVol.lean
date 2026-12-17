import PriceRouted
namespace Erdos137.Price
open Matrix Erdos137.Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {E I J K N : Type} [Field E] [Fintype I] [Fintype J] [Fintype K] [Fintype N]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq N]
    {X : Matrix I J E} {Y : Matrix J K E} {x y : E}

def Vol (X : Matrix I J E) (x : E) := ∃ e : J ≃ I, x * (X.submatrix e id).det^2 = 1

namespace Vol
omit [Fintype I] [DecidableEq I] in
theorem every (h : Vol X x) (e : J ≃ I) : x * (X.submatrix e id).det^2 = 1 := by
  obtain ⟨d,hd⟩ := h
  let σ := e.trans d.symm
  have he : X.submatrix e id = (X.submatrix d id).submatrix σ id := by
    ext i j
    simp [σ]
  rw [he,det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simpa [h] using hd

omit [Fintype I] [DecidableEq I] in
theorem uniq (h : Vol X x) (h' : Vol X y) : x = y := by
  obtain ⟨e,he⟩ := h'
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one he) ((h.every e).trans he.symm)

omit [Fintype I] [DecidableEq I] in
theorem mul (h : Vol X x) (h' : Vol Y y) : Vol (X*Y) (x*y) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := h'
  have heq : X.submatrix (d.trans e) d = (X.submatrix e id).submatrix d d := rfl
  refine ⟨d.trans e,?_⟩
  rw [← submatrix_mul_equiv X Y _ d _,heq,det_mul,det_submatrix_equiv_self,mul_pow,
    mul_mul_mul_comm,he,hd,one_mul]

omit [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N] in
theorem reindex (h : Vol X x) (d : N ≃ I) (e : K ≃ J) : Vol (X.submatrix d e) x := by
  obtain ⟨a,ha⟩ := h
  refine ⟨(e.trans a).trans d.symm,?_⟩
  have he : (X.submatrix d e).submatrix ((e.trans a).trans d.symm) id =
      (X.submatrix a id).submatrix e e := by ext; simp
  rw [he,det_submatrix_equiv_self,ha]

theorem square {M : Matrix I I E} (h : x * M.det^2 = 1) : Vol M x :=
  ⟨.refl _,h⟩

theorem one : Vol (1 : Matrix I I E) 1 := square (by simp)

omit [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N] in
theorem upper {Y : Matrix N K E} (h : Vol X x) (h' : Vol Y y) (B : Matrix I K E) :
    Vol (fromBlocks X B 0 Y) (x*y) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := h'
  refine ⟨e.sumCongr d,?_⟩
  have heq : (fromBlocks X B (0:Matrix N J E) Y).submatrix (e.sumCongr d) id =
      fromBlocks (X.submatrix e id) (B.submatrix e id) 0 (Y.submatrix d id) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [heq,det_fromBlocks_zero₂₁,mul_pow,mul_mul_mul_comm,he,hd,one_mul]

end Vol
end
noncomputable section
namespace Vol
variable {E I J : Type} [Field E] [Fintype I] [Fintype J] {X : Matrix I J E} {x : E}
theorem at_cut [LinearOrder J] {q : I → ℕ} {d : J → ℕ} {b : ℕ}
    {r : Live d b → I → E} (hx : ExactCut q d b X r x) :
    Vol (X.submatrix (fun i : Live q b => i.val) (fun i : Live d b => i.val)) x := by
  obtain ⟨hu,e,he⟩ := hx
  rw [← he]
  exact ⟨e,cut_det_mul e hu⟩

end Vol
end
end Erdos137.Price
#print axioms Erdos137.Price.Vol.mul
