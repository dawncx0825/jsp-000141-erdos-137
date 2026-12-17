import JSP300.GraphDual
import JSP300.GraphBound

namespace Erdos364.ArchRoot
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
noncomputable section

lemma outer_hermitian (x y : ℂ) : (outer x y).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [outer,mul_comm]

variable {ι : Type*} [Fintype ι] {r ζ : ℂ} {t : ι → ℂ} {w : ι → ℝ}

lemma graph_hermitian (r ζ : ℂ) (t : ι → ℂ) (w : ι → ℝ) :
    (graph r ζ t w).IsHermitian := by
  classical
  apply ((outer_hermitian _ _).add (outer_hermitian _ _)).add
  suffices ∀ s : Finset ι, (∑ i ∈ s, (w i:ℂ) • projector (t i)).IsHermitian from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [IsHermitian]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    refine IsHermitian.add ?_ ih
    rw [projector,← Complex.ofReal_inv]
    apply IsHermitian.smul
    · exact (outer_hermitian _ _).smul (by simp [IsSelfAdjoint])
    · simp [IsSelfAdjoint]

lemma graph_positive (hk : 2 ≤ Fintype.card ι) {b c : ℝ} (hc : 0 < c)
    (hw : ∀ i, c ≤ w i) (hb : b ≤ 1/2)
    (hf : ∀ x y : ℂ, (1-b)*(‖x‖^2+‖y‖^2) ≤ energy (frame t) x y) :
    (graph r ζ t w).PosDef := by
  have hH := graph_hermitian r ζ t w
  apply PosDef.of_dotProduct_mulVec_pos hH
  intro x hx
  rw [Complex.pos_iff,vec_energy]
  constructor
  · have h0 : 0 < ‖x 0‖^2+‖x 1‖^2 := by
      by_cases h : x 0 = 0
      · have h1 : x 1 ≠ 0 := by
          intro h'
          apply hx
          ext i
          fin_cases i <;> assumption
        positivity
      · positivity
    have h1 : 0 < 1-b := by linarith
    have he := lt_of_lt_of_le (mul_pos h1 h0) (hf _ _)
    exact lt_of_lt_of_le (mul_pos (by positivity) he) (graph_lower r ζ hw _ _)
  · exact (Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm x x)).symm

end
end Erdos364.ArchRoot
