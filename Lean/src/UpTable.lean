import UpQuadratic

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Price Finset NumberField
open Erdos137.Scalar.Sink
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {X M : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : good K M)
  (hx : 1 ≤ (X:ℝ)) (h : (ZMod M)ˣ) {J : Type} [Fintype J] (act : J → Gal(E/ℚ))
  {t : ℝ} (ht : (X:ℝ) ≤ t)

def actualCore (s z : J × Cell X) := dot hζ X (galSingle act s) (galSingle act z)
def actualUnit (z : Bool × Cell X) : Actual E := lift hζ (unitTest hm h z)
include hm hg hu hx ht

theorem project_dot (F : Pair.Rows) (T : Actual E) :
    dot hζ t (lift hζ F) T = Pair.normPair M t F (project hζ T) := by
  rw [dot,actual_project hζ hm hg hu one_pos (hx.trans ht),Price.degree hζ hm,
    mul_left_comm (2:ℝ),mul_div_mul_left _ _ (fiber_pos hζ hm).ne']
  rfl

theorem unit_cost (z : Bool × Cell X) :
    err ((table hζ hm hx h act (actualCore hζ act)).leaf z) t =
    dot hζ t (actualUnit hζ hm h z) (actualUnit hζ hm h z) := by
  rw [table_leaf _ _ _ _ _ _ _ ht]
  exact (actual_W hζ hm hg hu one_pos (hx.trans ht) _).symm

theorem table_cost (b : Bool × Cell X → ℕ) (f : J × Cell X → ℕ) :
    let V := blend (actualUnit hζ hm h) b
    let U := blend (galSingle act) f
    (table hζ hm hx h act (actualCore hζ act)).W b f t =
      dot hζ t (fun g => (V g).plus (U g)) (fun g => (V g).plus (U g)) := by
  dsimp only
  rw [table_rows _ _ _ _ _ _ _ _ ht,energy_plus hζ (hx.trans ht),
    core_energy hζ (hx.trans ht) _ _ hx ht (single_fixed act),
    dot_both hζ (hx.trans ht) _ _ b f]
  congr 1
  · exact congrArg (· + quadratic (actualCore hζ act) f)
      (actual_W hζ hm hg hu one_pos (hx.trans ht) (extensionTest hm h b)).symm
  simp only [mul_sum,actualUnit,project_dot hζ hm hg hu hx ht,mul_assoc]

end
end Erdos137.Up
#print axioms Erdos137.Up.table_cost
#print axioms Erdos137.Up.unit_cost
