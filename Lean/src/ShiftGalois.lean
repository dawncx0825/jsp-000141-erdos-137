import ShiftBudget
import ShiftFolded
import PriceProjection

namespace Erdos137.Shift.Band
open Erdos137.Relative Erdos137.Scalar.Sink Finset Pair NumberField
open scoped Classical
noncomputable section
variable {X M : ℕ} {E : Type} [Field E] [NumberField E] [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hx : 1 ≤ (X:ℝ))
  (h : (ZMod M)ˣ) {J : Type} [Fintype J] (g : J → Gal(E/ℚ))

def galIndicator (s : J × Cell X) (σ : Gal(E/ℚ)) (c : Cell X) : ℝ :=
  if g s.1 = σ ∧ s.2 = c then 1 else 0

def galSingle (s : J × Cell X) : Price.Actual E := fun σ => fixed (galIndicator g s σ)

omit [Fintype J] in
theorem single_eval (s : J × Cell X) (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) :
    (galSingle g s σ).eval u = if g s.1 = σ ∧ inside s.2 u then 1 else 0 := by
  rw [galSingle,fixed_eval _ hu,sum_eq_single s.2]
  · simp only [galIndicator,eq_self,and_true]
    by_cases hb : inside s.2 u <;> simp [hb]
  · exact fun c _ hc => by simp [galIndicator,Ne.symm hc]
  simp

def table (K : J × Cell X → J × Cell X → ℝ) : Account J X :=
  fullBook hm hx h (fun s => folded hζ (galIndicator g s)) K

theorem table_rows (K : J × Cell X → J × Cell X → ℝ)
    (b : Bool × Cell X → ℕ) (f : J × Cell X → ℕ) {t : ℝ} (ht : (X:ℝ) ≤ t) :
    (table hζ hm hx h g K).W b f t =
      W M 1 t (extensionTest hm h b) + quadratic K f +
      ∑ z, ∑ s, (2*(b z:ℝ)*f s) *
        normPair M t (unitTest hm h z) (Price.project hζ (galSingle g s)) := by
  rw [table,fullBook_rows,max_eq_right ht]
  congr 1
  refine sum_congr rfl fun z _ => sum_congr rfl fun s _ => ?_
  congr 1
  exact folded_pair hζ (galIndicator g s) (unitTest hm h z) (hx.trans ht)

theorem table_bound (K : J × Cell X → J × Cell X → ℝ) :
    (table hζ hm hx h g K).CoreBound (size K) := replace_bound (ledger hm hx h (fun s => folded hζ (galIndicator g s))) K

theorem table_leaf (K : J × Cell X → J × Cell X → ℝ)
    (z : Bool × Cell X) {t : ℝ} (ht : (X:ℝ) ≤ t) :
    err ((table hζ hm hx h g K).leaf z) t = W M 1 t (unitTest hm h z) := by
  rw [table,fullBook_leaf,max_eq_right ht]

end
end Erdos137.Shift.Band
#print axioms Erdos137.Shift.Band.single_eval
#print axioms Erdos137.Shift.Band.table_rows
#print axioms Erdos137.Shift.Band.table_bound
