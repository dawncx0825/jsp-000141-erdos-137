import GeomNodeWarp

/- The two triangular factors may come from different adjacent
   sheets. Their off-diagonal supports need no global strict order
   on the rows. A potential on each edge suffices. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Node.Tri
open MvPolynomial Finset
open scoped Classical
variable {I α K : Type} [Fintype I] [Fintype α] [Field K] {w : α → ℝ} {U L : Mat I}
  {t : Tri w U L} {φ : I → ℝ} {M : ℝ}

structure Potential (t : Tri w U L) (φ : I → ℝ) (M : ℝ) : Prop where
  loss : 0 ≤ M
  room : M ≤ t.gain
  spread : ∀ k i, φ i - φ k + M ≤ t.gain
  up : ∀ k r, U k r ≠ 0 → k ≠ r → φ k + M ≤ φ r
  down : ∀ r i, L r i ≠ 0 → i ≠ r → t.D i + (φ r - φ i) + M ≤ t.D r

namespace Potential
variable (p : Potential t φ M) (N : Node I) (Z : I → I → Pol α) (n : ℕ)

include p in
theorem linear (k i : I) (h : k ≠ i) :
    High w (t.D i + (φ k - φ i) + M) (prodVec (matrix U) (source t.d L i) k) := by
  refine High.sum fun r _ => ?_
  by_cases hu : U k r = 0
  · rw [matrix,hu,map_zero,zero_mul]
    exact High.zero
  by_cases hl : L r i = 0
  · simp only [source,matrix,hl,map_zero,mul_zero]
    exact High.zero
  suffices hh : t.D i + (φ k - φ i) + M ≤ t.D r from
    (((t.d_high r).weaken hh).right _).left _
  by_cases he : k = r
  · subst r
    linarith only [p.down k i hl h.symm]
  by_cases hi : i = r
  · subst r
    linarith only [p.up k i hu he]
  linarith only [p.up k r hu he,p.down r i hl hi,p.loss]

include p in
theorem remainder_high (k i : I) :
    High w (t.D i + (φ k - φ i) + M) (t.remainder N Z n k i) := by
  by_cases h : k = i
  · subst k
    simp only [remainder,ite_true,sub_self,add_zero]
    exact (t.diagonal N Z n i).weaken (add_le_add le_rfl p.room)
  have h₁ := (t.nonlinear N Z n k i).weaken
    (show t.D i + (φ k - φ i) + M ≤ t.D k + t.D i by
      linarith only [p.spread i k,show t.gain ≤ t.D k from t.large k])
  simpa only [remainder,ite_eq_right h,sub_zero,sub_add_cancel] using h₁.add (p.linear k i h)

include p in
theorem deform_high (k i : I) {P : MvPolynomial α K}
    (hp : P.support ⊆ (t.remainder N Z n k i).support) :
    High (shiftWeight w M) (t.D i + (φ k - φ i)) (t.deform k i P) := by
  have hr := ((p.remainder_high N Z n k i).preserve hp).warp p.loss
  rw [add_sub_cancel_right] at hr
  unfold deform
  refine High.add ?_ hr
  split
  · subst k
    rw [sub_self,add_zero]
    exact High.var (w := shiftWeight w M) (A := K) (some (t.coord i))
  exact High.zero

end Potential
end Erdos137.Relative.Hermite.Node.Tri
#print axioms Erdos137.Relative.Hermite.Node.Tri.Potential.deform_high
