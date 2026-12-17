import UpStable
import PriceExpand

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Price Finset NumberField
open scoped Classical
noncomputable section
variable {X M : ℕ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (ht : 1 ≤ t)
  {J S : Type} [Fintype J] [Fintype S]

def dot (t : ℝ) (V U : Actual E) :=
  actual hζ 1 t V U / (2*Fintype.card Gal(E/ℚ))

def blend (V : J → Actual E) (b : J → ℕ) : Actual E :=
  fun g => JumpTest.sum univ (fun i => JumpTest.scale (b i) (V i g))

theorem dot_comm (V U : Actual E) : dot hζ t V U = dot hζ t U V := by
  rw [dot,dot,actual_comm]

include ht

theorem dot_blend (V : J → Actual E) (U : Actual E) (b : J → ℕ) :
    dot hζ t (blend V b) U = ∑ i, b i * dot hζ t (V i) U := by
  unfold blend; rw [dot,actual_weighted hζ one_pos ht univ (fun i => (b i:ℝ)) V U,sum_div]
  simp only [dot,mul_div_assoc]

theorem dot_both (V : J → Actual E) (U : S → Actual E) (b : J → ℕ) (f : S → ℕ) :
    dot hζ t (blend V b) (blend U f) = ∑ i, ∑ s, (b i:ℝ)*f s*dot hζ t (V i) (U s) := by
  rw [dot_blend hζ ht]
  refine sum_congr rfl fun i _ => ?_
  rw [dot_comm,dot_blend hζ ht,mul_sum]
  exact sum_congr rfl fun s _ => by rw [dot_comm,mul_assoc]

theorem energy_plus (V U : Actual E) :
    dot hζ t (fun g => (V g).plus (U g)) (fun g => (V g).plus (U g)) =
      dot hζ t V V + dot hζ t U U + 2*dot hζ t V U := by
  have he (R : Actual E) : dot hζ t (fun g => (V g).plus (U g)) R =
      dot hζ t V R + dot hζ t U R := by
    rw [dot,actual_plus hζ one_pos ht V U R,add_div]; rfl
  rw [he,dot_comm hζ V,he,dot_comm hζ U (fun g => (V g).plus (U g)),he,dot_comm hζ U V]
  ring

theorem core_energy (V : S → Actual E) (f : S → ℕ) (hx : 1 ≤ (X:ℝ))
    (hy : (X:ℝ) ≤ t) (hf : ∀ s, fixedRange X (V s)) :
    dot hζ t (blend V f) (blend V f) =
      quadratic (fun s z => dot hζ X (V s) (V z)) f := by
  rw [dot_both hζ ht,quadratic]
  refine sum_congr rfl fun s _ => sum_congr rfl fun z _ => ?_
  rw [dot,dot,fixedRange.actual_eq hζ (hf s) (hf z) hx hy]

end
end Erdos137.Up
#print axioms Erdos137.Up.dot_both
#print axioms Erdos137.Up.energy_plus
#print axioms Erdos137.Up.core_energy
