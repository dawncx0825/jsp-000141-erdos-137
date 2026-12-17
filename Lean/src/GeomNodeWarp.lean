import GeomNodeLeading
import GeomScoreWarp

/- Insert the deformation after algebraic coefficient approximation.
   The principal diagonal survives specialization exactly. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Node.Tri
open MvPolynomial
open scoped Classical

variable {I α K : Type} [Fintype I] [Fintype α] [Field K] {w : α → ℝ} {U L : Mat I}
  (t : Tri w U L) (N : Node I) (Z : I → I → Pol α) (n : ℕ)

def remainder (k i : I) := N.transmitted U L Z t.d n k i -
  if k = i then X (t.coord i) else 0

def deform (k i : I) (P : MvPolynomial α K) : MvPolynomial (Option α) K :=
  (if k = i then X (some (t.coord i)) else 0) + warp P

omit [Fintype I] [Fintype α] in
theorem specialize_deform (k i : I) (P : MvPolynomial α K) :
    Newton.specialize (t.deform k i P) = if k = i then X (t.coord i) else 0 := by
  rw [deform,map_add,warp_spec,add_zero]
  split <;> simp [Newton.specialize, Newton.coord]

theorem deform_high {M : ℝ} (hM : 0 ≤ M) (hg : M ≤ t.gain)
    (k i : I) {P : MvPolynomial α K}
    (hp : P.support ⊆ (t.remainder N Z n k i).support) :
    High (shiftWeight w M) (if k = i then t.D i else max (t.D k) (t.D i) - M)
      (t.deform k i P) := by
  by_cases he : k = i
  · subst k
    simp only [remainder, deform, ite_true] at *
    exact (High.var (some (t.coord i))).add
      ((((t.diagonal N Z n i).preserve hp).warp hM).weaken (by change t.D i ≤ _; linarith))
  · simp [remainder, deform, he] at hp ⊢
    exact ((t.off N Z n k i).preserve hp).warp hM

theorem shift_high {M : ℝ} (hM : 0 ≤ M) (h : Vec I) (k : I) {P : MvPolynomial α K}
    (hp : P.support ⊆ (N.offset U Z t.d h n k - prodVec (matrix U) (constants h) k).support) :
    High (shiftWeight w M) (t.D k - M) (warp P) :=
  ((t.shift N Z n h k).preserve hp).warp hM

end Erdos137.Relative.Hermite.Node.Tri
#print axioms Erdos137.Relative.Hermite.Node.Tri.specialize_deform
#print axioms Erdos137.Relative.Hermite.Node.Tri.deform_high
#print axioms Erdos137.Relative.Hermite.Node.Tri.shift_high
