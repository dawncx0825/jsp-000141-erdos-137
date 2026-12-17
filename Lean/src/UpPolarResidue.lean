import UpPolarNull
namespace Erdos137.Calibration
open Finset Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
   (R : Matrix (Fin n) (Fin n) F) (j : Fin n)

def residueMatch (d : ℕ → ℝ) (i : Fin n) (a : Fin n → F) (k : ℕ) :=
  First i a ∧ k ≤ i.val+1 ∧
    (∃ x ∈ headSpace F n k, a ᵥ* R = x ᵥ* R) ∧
    0 ≤ (d k-d (i.val+1))/2 ∧ (d k-d (i.val+1))/2 ≤ d 0/2

theorem residue_match (hl : R.IsLowerTriangular) (hR : ∀ i, R i i = 0 ↔ i = j)
    (d : ℕ → ℝ) (hd : Antitone d) (hn : ∀ i, 0 ≤ d i) :
    ∃ (a : Fin n → Fin n → F) (k : Fin n → ℕ),
      (∀ i, residueMatch R d i (a i) (k i)) ∧
      (∑ i, (d (k i)-d (i.val+1))/2) = (d 0-d (j.val+1))/2 := by
  obtain ⟨a,w,_,hw,_⟩ := simultaneous (nullRows R) d hd hn
  refine ⟨a,birth (nullRows R),fun i => ?_,?_⟩
  · refine ⟨(hw i).1,birth_le _ _,?_,?_⟩
    · obtain ⟨x,hx,y,hy,h⟩ := Submodule.mem_sup.mp (hw i).2.1
      exact ⟨y,hy,by rw [← h,add_vecMul,(null_iff R x).mp hx,zero_add]⟩
    rw [← (hw i).2.2.1]
    exact (hw i).2.2.2.2.2
  rw [← sum_div,pivot_sum]
  simp [null_pivot R j hl hR]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.residue_match
