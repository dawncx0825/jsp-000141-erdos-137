import GeomNodeScore

/- The diagonal leading coefficient is exactly one even for finite
   approximants. Every other diagonal term gains the frequency gap. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Node.Tri
open Finset
open scoped Classical
variable {I α : Type} [Fintype I] [Fintype α] {w : α → ℝ} {U L : Mat I}
  (t : Tri w U L) (N : Node I) (Z : I → I → Pol α) (n : ℕ)

theorem off_linear (k i : I) :
    High w (max (t.D k) (t.D i)) (prodVec (matrix U) (source t.d L i) k) := by
  refine High.sum fun r _ => ?_
  by_cases hu : U k r = 0
  · rw [matrix,hu,map_zero,zero_mul]
    exact High.zero
  by_cases hl : L r i = 0
  · simp only [source,matrix,hl,map_zero,mul_zero]
    exact High.zero
  exact (((t.d_high r).weaken (max_le (t.up_le k r hu) (t.down_le r i hl))).right _).left _

theorem diag_linear (i : I) :
    High w (t.D i+t.gain)
      (prodVec (matrix U) (source t.d L i) i - MvPolynomial.X (t.coord i)) := by
  let f (r : I) := matrix U i r * source t.d L i r
  have he : f i = MvPolynomial.X (t.coord i) := by
    unfold f source d matrix
    calc
      _ = MvPolynomial.C (U i i * t.factor i * L i i) * MvPolynomial.X (t.coord i) := by
        rw [map_mul,map_mul]
        ring
      _ = _ := by rw [t.diag,map_one,one_mul]
  change High w _ ((∑ r, f r) - _)
  rw [← he, ← sum_erase_eq_sub (mem_univ i)]
  refine High.sum fun r hr => ?_
  by_cases hu : U i r = 0
  · unfold f
    rw [matrix,hu,map_zero,zero_mul]
    exact High.zero
  exact (((t.d_high r).weaken (t.upper i r hu (mem_erase.mp hr).1.symm)).right _).left _

theorem off (k i : I) :
    High w (max (t.D k) (t.D i)) (N.transmitted U L Z t.d n k i) := by
  have h₁ : 0 ≤ t.D i := t.nonneg _
  have h₂ : 0 ≤ t.D k := t.nonneg _
  have h := (t.nonlinear N Z n k i).weaken
    (max_le (le_add_of_nonneg_right h₁) (le_add_of_nonneg_left h₂))
  simpa only [sub_add_cancel] using h.add (t.off_linear k i)

theorem diagonal (i : I) :
    High w (t.D i+t.gain)
      (N.transmitted U L Z t.d n i i - MvPolynomial.X (t.coord i)) := by
  have h := (t.nonlinear N Z n i i).weaken (add_le_add le_rfl (t.large i))
  simpa only [sub_add_sub_cancel] using h.add (t.diag_linear i)

theorem shift (h : Vec I) (k : I) :
    High w (t.D k) (N.offset U Z t.d h n k - prodVec (matrix U) (constants h) k) := by
  rw [offset,approx,zero_add,prod_eq,map_add,Pi.add_apply,← prod_eq,← prod_eq,add_sub_cancel_left]
  simpa only [add_zero] using t.incoming_high Z (s := 0)
    (y := constants (bar h) - prodVec (matrix N.C)
      (N.loop (incoming t.d Z) (constants h + prodVec (incoming t.d Z) (constants (bar h))) n))
    (fun _ => High.generic t.nonneg _) k

end Erdos137.Relative.Hermite.Node.Tri
#print axioms Erdos137.Relative.Hermite.Node.Tri.diagonal
#print axioms Erdos137.Relative.Hermite.Node.Tri.off
#print axioms Erdos137.Relative.Hermite.Node.Tri.shift
