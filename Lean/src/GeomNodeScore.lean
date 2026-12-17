import GeomNodeAffine
import GeomScore

/- Polynomial support bounds before adjoining the deformation variable.
   Lower and upper triangular matrices use the shared edge order. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Node
open Finset

variable {I α : Type} [Fintype I] [Fintype α] {w : α → ℝ} {s : ℝ}

theorem prod_high (hw : ∀ j, 0 ≤ w j) (M : I → I → Pol α) {y : I → Pol α}
    (h : ∀ i, High w s (y i)) (k : I) : High w s (prodVec M y k) := by
  refine High.sum fun j _ => ?_
  simpa only [zero_add] using (High.generic hw (M k j)).mul (h j)

theorem loop_high (N : Node I) (hw : ∀ j, 0 ≤ w j) (Z : I → I → Pol α)
    {y : I → Pol α} (h : ∀ i, High w s (y i)) (n : ℕ) :
    ∀ k, High w s (N.loop Z y n k) := by
  induction n with
  | zero => exact fun _ => High.zero
  | succ n ih =>
    intro k
    rw [loop,Pi.sub_apply]
    exact (h k).sub (prod_high hw _ (prod_high hw _ ih) k)

structure Tri (w : α → ℝ) (U L : Mat I) where
  coord : I → α
  factor : Vec I
  gain : ℝ
  nonneg : ∀ j, 0 ≤ w j
  gain_pos : 0 ≤ gain
  large : ∀ i, gain ≤ w (coord i)
  upper : ∀ k r, U k r ≠ 0 → k ≠ r → w (coord k) + gain ≤ w (coord r)
  lower : ∀ r i, L r i ≠ 0 → i ≠ r → w (coord i) + gain ≤ w (coord r)
  diag : ∀ i, U i i * factor i * L i i = 1

namespace Tri
variable {U L : Mat I} (t : Tri w U L)

def D (i : I) := w (t.coord i)
def d (i : I) : Pol α := MvPolynomial.C (t.factor i) * MvPolynomial.X (t.coord i)

omit [Fintype I] in
theorem d_high (i : I) : High w (t.D i) (t.d i) :=
  (High.var _).left _

omit [Fintype I] [Fintype α] in
theorem up_le (k r : I) (h : U k r ≠ 0) : t.D k ≤ t.D r := by
  by_cases he : k = r
  · exact he ▸ le_rfl
  exact (le_add_of_nonneg_right t.gain_pos).trans (t.upper k r h he)

omit [Fintype I] [Fintype α] in
theorem down_le (r i : I) (h : L r i ≠ 0) : t.D i ≤ t.D r := by
  by_cases he : i = r
  · exact he ▸ le_rfl
  exact (le_add_of_nonneg_right t.gain_pos).trans (t.lower r i h he)

omit [Fintype I] in
theorem source_high (i r : I) : High w (t.D i) (source t.d L i r) := by
  by_cases h : L r i = 0
  · rw [source,matrix,h,map_zero,mul_zero]
    exact High.zero
  exact ((t.d_high r).weaken (t.down_le r i h)).right _

theorem incoming_high (Z : I → I → Pol α) {y : I → Pol α}
    (h : ∀ i, High w s (y i)) (k : I) :
    High w (t.D k + s) (prodVec (matrix U) (prodVec (incoming t.d Z) y) k) := by
  refine High.sum fun r _ => ?_
  by_cases hu : U k r = 0
  · rw [matrix,hu,map_zero,zero_mul]
    exact High.zero
  apply High.left
  refine High.sum fun j _ => ?_
  have hd : High w (t.D k) (incoming t.d Z r j) := by
    unfold incoming
    have h₁ := ((t.d_high r).mul (High.generic t.nonneg (Z r j))).mul
      (High.generic t.nonneg (t.d j))
    simpa only [add_zero] using h₁.weaken (show t.D k ≤ t.D r + 0 + 0 by
      simpa only [add_zero] using t.up_le k r hu)
  exact hd.mul (h j)

theorem nonlinear (N : Node I) (Z : I → I → Pol α) (n : ℕ) (k i : I) :
    High w (t.D k + t.D i)
      (N.transmitted U L Z t.d n k i - prodVec (matrix U) (source t.d L i) k) := by
  rw [transmitted,part_eq,prod_eq,map_sub, Pi.sub_apply,← prod_eq,← prod_eq,sub_sub_cancel_left]
  exact (t.incoming_high Z (prod_high t.nonneg _
    (loop_high N t.nonneg _ (t.source_high i) n)) k).neg

end Tri
end Erdos137.Relative.Hermite.Node
#print axioms Erdos137.Relative.Hermite.Node.Tri.nonlinear
