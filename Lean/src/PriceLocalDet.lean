import PriceCell
import ScalarFramePF
import PriceSlots

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Sink
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Module Real
open scoped Classical
noncomputable section

variable {E I G : Type} [Field E] [NumberField E] [Fintype I] {X M Z r q w k : ℕ}
  {F : Family G E I X} {Y : ℝ} {h : I → (ZMod M)ˣ} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  {Q : ∀ i, Lines (F.J i) (orbit hm hf (h i)) Y Z} {t : ℝ}
  {u : E} {hu : u^2=3}
  (P : Layout F Q r q w k t (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))
  (l : ℕ) (σ : ∀ i, F.J i → Gal(E/ℚ)) (v : FinPlace E)

def detCell (i : I) (j : F.J i) (s : Cell X) :=
  -log (v.abv (σ i j (multiplier (hu:=hu) P l i (j,s))))

def localDetRate (D : ℕ) (a : ℝ) :=
  ∑ i, ∑ j, Price.cellRate (detCell (hu:=hu) P l σ v i j) v.resPrime.val D a

theorem localDet_eval {D : ℕ} (hx : 1 ≤ X) (hd : Nat.log v.resPrime.val X ≤ D) :
    Pair.Eval (1/(v.resPrime.val:ℝ)) 1 (localDetRate (hu:=hu) P l σ v D)
      (localDet (hu:=hu) P l σ v) := by
  have hh : X < v.resPrime.val ^ (D+1) :=
    (Nat.log_lt_iff_lt_pow v.resPrime.prop.one_lt (Nat.ne_of_gt hx)).mp (Nat.lt_succ_of_le hd)
  unfold localDet
  refine Pair.Eval.sum univ fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact Pair.Eval.sum univ fun j _ =>
    Price.cells_eval (detCell (hu:=hu) P l σ v i j) v.resPrime.prop hx hh

omit [Fintype I] in
theorem detCell_eq (i : I) (j : F.J i) (s : Cell X) :
    detCell (hu:=hu) P l σ v i j s =
      ∑ b ∈ range Z, price (Price.slotMap v (σ i j)
        (steps (hu:=hu) P l i (j,s) (b+1)).factor) := by
  have hn (b : ℕ) (_ : b ∈ range Z) :
      v.abv (σ i j (steps (hu:=hu) P l i (j,s) (b+1)).factor) ≠ 0 :=
    (v.abv.pos ((map_ne_zero (σ i j)).mpr (steps (hu:=hu) P l i (j,s) (b+1)).factor_ne)).ne'
  simp only [detCell,multiplier,map_prod,price,Price.slot_norm,sum_neg_distrib]
  rw [log_prod hn]

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.localDet_eval
#print axioms Erdos137.Scalar.Frame.detCell_eq
