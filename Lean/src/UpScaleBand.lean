import UpBands
import UpTally
import PriceTrace

namespace Erdos137.Up
open Finset NumberField Erdos137.Shift Erdos137.Price Erdos137.Relative.Joint
open Erdos137.Trace
open scoped Classical BigOperators
noncomputable section
variable {E : Type} [Field E] [NumberField E] (J : Pieces E) {c : ℝ} (hc : 0 < c) (κ : ℝ)

include hc in
lemma scale_gap (l r u v : ℝ) : gapCost (c*l) (c*r) (c*u) (c*v) = c*gapCost l r u v := by
  unfold gapCost
  rw [← mul_sub,← mul_sub,← mul_sub,← mul_sub]
  simp only [logPart_mul hc]
  ring

include hc in
lemma scale_plus (l r u v : ℝ) : plusCost (c*l) (c*r) (c*u) (c*v) = c*plusCost l r u v := by
  unfold plusCost
  rw [← mul_add,← mul_add,← mul_add,← mul_add]
  simp only [logPart_mul hc]
  ring

lemma scale_width (c : ℝ) : J.width (c*κ) = c*J.width κ := by
  rw [Pieces.width_eq,Pieces.width_eq,mul_assoc]

include hc in
lemma scale_diag (i : Fin J.N) : J.diag (c*κ) i = c*J.diag κ i := by
  have hp : J.p (c*κ) i = c*J.p κ i := (mul_div_assoc ..)
  have hq : J.q (c*κ) i = c*J.q κ i := (mul_div_assoc ..)
  rw [Pieces.diag,Pieces.diag,Pieces.m,Pieces.m,hp,hq,← mul_sub]
  simp only [logPart_mul hc]
  ring

include hc in
lemma scale_cross (σ : E →+* ℂ) (i j : Fin J.N) :
    J.crossed (c*κ) σ i j = c*J.crossed κ σ i j := by
  have hp (z : Fin J.N) : J.p (c*κ) z = c*J.p κ z := mul_div_assoc ..
  have hq (z : Fin J.N) : J.q (c*κ) z = c*J.q κ z := mul_div_assoc ..
  simp only [Pieces.crossed,hp,hq,mul_le_mul_iff_right₀ hc,scale_gap hc,scale_plus hc]
  split_ifs <;> simp

include hc in
lemma scale_arch : J.arch (c*κ) = c*J.arch κ := by
  rw [Pieces.arch,Pieces.arch,mul_expect]
  refine expect_congr rfl fun σ _ => ?_
  simp only [scale_diag J hc,scale_cross J hc,← mul_sum]
  ring

variable {t : ℝ}
lemma same_ends (ht : 1 ≤ t) {W V : JumpTest}
    (h : ∀ u, 1 ≤ u → u < t → W.eval u = V.eval u) (f : ℝ → ℝ) :
    W.ends 1 t f = V.ends 1 t f := by
  let s := knots 1 t W ∪ knots 1 t V
  have hs (x : ℝ) (hx : x ∈ s) : 1 ≤ x ∧ x < t :=
    (mem_union.mp hx).elim (knots_bounds _ _ _) (knots_bounds _ _ _)
  obtain ⟨y,hy⟩ := ends_grid ht s hs
  rw [hy W subset_union_left,hy V subset_union_right]
  exact sum_congr rfl fun x hx => by rw [h x (hs x hx).1 (hs x hx).2]

variable [IsGalois ℚ E]
lemma same_kernel (ht : 1 ≤ t) (W V : Actual E)
    (h : ∀ σ u, 1 ≤ u → u < t → (W σ).eval u = (V σ).eval u)
    (g z : Gal(E/ℚ)) (K : ℝ → ℝ → ℝ) :
    Pair.kernel 1 t K (W g) (W z) = Pair.kernel 1 t K (V g) (V z) := by
  rw [Pair.kernel,Pair.kernel,same_ends ht (h g)]
  exact congrArg (V g |>.ends 1 t) (funext fun x => same_ends ht (h z) _)

lemma same_arch (ht : 1 ≤ t) (W V : Actual E)
    (h : ∀ σ u, 1 ≤ u → u < t → (W σ).eval u = (V σ).eval u) :
    meanArch 1 t W W = meanArch 1 t V V := by
  refine expect_congr rfl fun φ _ => sum_congr rfl fun g _ => ?_
  exact congrArg₂ (· + ·) (same_kernel ht W V h _ _ _) (same_kernel ht W V h _ _ _)

end
end Erdos137.Up
#print axioms Erdos137.Up.scale_arch
#print axioms Erdos137.Up.same_arch
