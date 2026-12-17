import GeomMuxExact
import OAI.NumberTheory.Beal.WindowPrice.Grid
import OAI.NumberTheory.Beal.WindowProtocol.Balance
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/- Adapted from OpenAI math d8a83e95 (Apache 2.0),
   OAI/NumberTheory/Beal/WindowPrice/Grid.lean. The terminal slot
   leaves a nonnegative surplus at every finite place. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Sensor WindowPrice.Mux Joint Finset Real
open scoped Classical BigOperators
variable {K X D : Type} [Field K] [NumberField K] {A : Env X} {κ : ℝ}
  [Fintype D] [DecidableEq D] (P : Mux K A Unit D 1) (g : Factor) {n : ℕ}

omit [NumberField K] in
theorem line_val (i : D) (f : Fiber n i) (j : Fin (n+1)) :
    (P.factor g (line i (j, f))).val =
      (P.factor g (line i (0, f))).val * ratio (P.base i) ^ j.val := by
  have hc (k : Fin (n+1)) : line i (k, f) i = k := by simp [line]
  have ho (j : Fin (n+1)) (k : {k : D // k ≠ i}) :
      line i (j, f) k = f k := by simp [line,k.property]
  simp only [factor, Positive.val_mul, ratioProd]
  conv_lhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  conv_rhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [hc,ho, Fin.val_zero, pow_zero, one_mul]
  ring

omit [NumberField K] [Fintype D] [DecidableEq D] in
theorem weight_width (i : D) :
    (P.win i).cut.I.mass * (P.base i).width =
      P.weight i * (1-ratio (P.base i)) := by
  have width : (P.base i).width = (1-ratio (P.base i)) / (P.base i).lo := by
    rw [Band.width, sub_div, show ratio (P.base i) = _ / _ from rfl,
      div_right_comm (P.base i).lo, div_self (P.base i).pos.ne']
  rw [width,weight]
  ring

omit [NumberField K] in
theorem grid_weight (n : ℕ) (f : D → ℝ) :
    (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) *
        (∑ i, (P.win i).cut.I.mass * (P.base i).width * f i) =
      ∑ F, (P.grid g n).weight F * (1 - ratio (P.base F.1) ^ (n+1)) * f F.1 := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← (line i).sum_comp (fun s => (P.factor g s).val), Fintype.sum_prod_type_right,
    Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have eq := sum_congr (s₁ := univ) rfl fun j _ => line_val P g i a j
  rw [eq,← Finset.mul_sum,weight_width]
  have hq : (∑ j : Fin (n+1), ratio (P.base i) ^ j.val) * (1 - ratio (P.base i)) =
      1 - ratio (P.base i) ^ (n+1) := by
    simp only [Fin.sum_univ_eq_sum_range (fun j => ratio (P.base i)^j)]
    linear_combination -geom_sum_mul (ratio (P.base i)) (n+1)
  rw [← hq]
  simp [grid,stretch,weight,div_eq_mul_inv]
  ring

theorem debt_le [Finite X] [Nonempty X] (n : ℕ) (v : FinPlace K) (hk : 0 < κ)
    (t : Test K A) (hp : t.Pure) (Y : Rows K A) (hm : Exact P (t + Y.test hk)) :
    (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * Y.finiteDebt v ≤
      (P.grid g n).dues κ v := by
  rw [← due_eval v hk t hp Y,← hm.weights]
  unfold due
  rw [grid_weight P g n (fun i => κ * -log (v.abv (P.win i).d)),Mux.dues]
  refine sum_le_sum fun F _ => ?_
  have h : 0 ≤ κ * -log (v.abv (P.win F.1).d) :=
    mul_nonneg hk.le (neg_nonneg.mpr (log_nonpos (v.abv.nonneg _) (v.abv_le_one _)))
  refine mul_le_mul_of_nonneg_right ?_ h
  exact mul_le_of_le_one_right ((P.grid g n).weight_pos F).le
    (sub_le_self _ (pow_pos (ratio_pos _) _).le)

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.grid_weight
#print axioms Erdos137.Relative.Multiplex.debt_le
