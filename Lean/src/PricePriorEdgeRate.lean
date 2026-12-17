import PricePriorEdges
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G) {e : ℝ} {H : B.J × I → ℝ} {f : Parts X Z → Sector}
  {J : Sector} (F : Group B e H f J) (Y : Stage E F.work.env) (hY : Y.Flat)
variable [IsGalois ℚ E] [IsTotallyComplex E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)

def edgeCount : ℝ :=
  ∑ i, ∑ l, (Fintype.card (A.m.Marked ((D i).V l)) : ℝ)

omit [IsTotallyComplex E] in
theorem edge_small (hh : 0 ≤ B.H) :
    edgeBill B hζ V U fee D A ≤ B.scale * (edgeCount hζ V U fee D A * (4 * eps G * B.H)) := by
  let w (j : MarkIndex B.J I X Z) := (Fintype.card (A.m.Marked (cells hζ V fee D j)) : ℝ)
  have h : B.scale * (edgeCount hζ V U fee D A * (4 * eps G * B.H)) =
      ∑ j : MarkIndex B.J I X Z, (2*B.ω₀) * batch G * (w j * (2 * eps G * B.H)) := by
    rw [Signals.scale,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul,
      w,cells,edgeCount]
    have hp : (∑ _ : B.J, edgeCount hζ V U fee D A) = Fintype.card B.J * edgeCount hζ V U fee D A := by simp only [sum_const,card_univ,nsmul_eq_mul]
    unfold edgeCount at hp
    erw [hp]
    ring
  rw [h,edgeBill]
  have hε : eps G ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  refine sum_le_sum fun j _ => ?_
  have h' : B.ω j ≤ 2*B.ω₀ := by
    linarith only [(abs_le.mp (B.dev j)).2,mul_le_mul_of_nonneg_right hε B.pos.le]
  have h₀ := eps_pos G
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' (by positivity)) (by positivity)
end
end Erdos137.Price
#print axioms Erdos137.Price.edge_small
